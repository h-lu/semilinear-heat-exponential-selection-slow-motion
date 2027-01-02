module

public import RigidityProof.ResidualIntegral

/-!
## Recovering early time energy by the selected translated estimate
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K C : ℝ} {x p f h v q l j : Path g} {u : Input g}
  {b r : H g} {J : Linearized P b r} {hg : Allowed g} {hp : Model P}

variable {L R σ A : ℝ}

theorem Forced.weighted (d : Forced hg J s T x p u f h)
    (hl : LineEstimate hg J σ C) :
    (∫ t, expPair (-σ) t (x t) (p t) ∂dt s T) ≤
      C * ∫ t, expPair (-σ) t (trueForce hg u p f t) (h t) ∂dt s T := by
  obtain ⟨v,l,hv,he⟩ := d.forwardR
  obtain ⟨q,j,hq,hh⟩ := d.backwardR
  let c := fun t => Real.exp (-σ*t)
  let a := fun t => c t * (-σ)
  have ha : Continuous a := by unfold a c; fun_prop
  have hd (t : ℝ) : HasDerivAt c (a t) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-σ)).exp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := d.trace
  have hi := hl (hv.mul d.order ha hd) (hq.mul d.order ha hd) d.order
    (by rw [h₁,smul_zero]) (by rw [h₂,smul_zero]) (by rw [h₃,smul_zero]) (by rw [h₄,smul_zero])
  simp only [pairSq_smul] at hi
  refine hi.trans_eq (congrArg (C * ·) (integral_congr_ae ?_))
  filter_upwards [he,hh] with t ht ht'
  have hu : a t • x t + c t • forwardR hg J σ (x t) (p t) (v t) (l t) =
      c t • forwardR hg J 0 (x t) (p t) (v t) (l t) := by
    simp only [a,forwardR,mul_smul,neg_smul,smul_add,zero_smul,smul_neg,smul_zero]
    abel
  have hw : -(a t • p t) + c t • backwardR J σ (x t) (p t) (q t) (j t) =
      c t • backwardR J 0 (x t) (p t) (q t) (j t) := by
    simp only [a,backwardR,mul_smul,neg_smul,smul_add,zero_smul,smul_neg,smul_zero,smul_sub,
      neg_zero]
    abel
  rw [forwardR_smul,backwardR_smul,hu,hw,ht,ht',pairSq_smul]
  rfl

theorem expPair_int (σ : ℝ) (hx : MemLp x 2 (dt s T)) (hp : MemLp p 2 (dt s T)) :
    Integrable (fun t => expPair σ t (x t) (p t)) (dt s T) := by
  have he : Continuous (fun t : ℝ => Real.exp (σ*t)) := by fun_prop
  have h₁ : MemLp ((fun t : ℝ => Real.exp (σ*t)) • x) 2 (dt s T) :=
    (dt_memLp he.continuousOn ∞).smul hx
  have h₂ : MemLp ((fun t : ℝ => Real.exp (σ*t)) • p) 2 (dt s T) :=
    (dt_memLp he.continuousOn ∞).smul hp
  simpa only [Pi.smul_apply',pairSq_smul,expPair] using pair_integrable h₁ h₂

theorem Forced.initial_mass (d : Forced hg J (-L) R x p u f h)
    (hl : LineEstimate hg J σ C) (hC : 0 ≤ C) (hL : 0 < L) (hR : L ≤ R)
    (hσ : σ ∈ Icc 0 (A/L)) :
    (∫ t, pairSq (x t) (p t) ∂dt 0 L) ≤ Real.exp A^4 * C *
      ∫ t, pairSq (trueForce hg u p f t) (h t) ∂dt (-L) R := by
  have hi := expPair_int (-σ) (dt_memLp d.cont.1 2) (dt_memLp d.cont.2 2)
  have hsub := dt_mono (neg_nonpos.mpr hL.le) hR
  have he := (le_div_iff₀ hL).mp hσ.2
  have hu := integral_mono_measure hsub (Eventually.of_forall fun t =>
    mul_nonneg (sq_nonneg _) (pairSq_nonneg _ _)) hi
  have hd := (hu.trans (d.weighted hl)).trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae (expPair_int _ d.true_mem d.backward)
      ((pair_integrable d.true_mem d.backward).const_mul (Real.exp A^2)) (by
        filter_upwards [dt_ae_closed (-L) R] with t ht
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (by linarith only [he,mul_le_mul_of_nonneg_left ht.1 hσ.1])) _)
          (pairSq_nonneg _ _))) hC)
  rw [integral_const_mul] at hd
  have hv := integral_mono_ae
    ((pair_integrable (dt_memLp d.cont.1 2) (dt_memLp d.cont.2 2)).mono_measure hsub)
    ((hi.mono_measure hsub).const_mul (Real.exp A^2)) (by
      filter_upwards [dt_ae_closed 0 L] with t ht
      unfold expPair
      rw [← mul_assoc,← mul_pow,← Real.exp_add]
      exact le_mul_of_one_le_left (pairSq_nonneg _ _) (one_le_pow₀ (Real.one_le_exp_iff.mpr
        (by linarith only [he,mul_le_mul_of_nonneg_left ht.2 hσ.1]))))
  rw [integral_const_mul] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by ring))

end Variation

end HeatRigidity
