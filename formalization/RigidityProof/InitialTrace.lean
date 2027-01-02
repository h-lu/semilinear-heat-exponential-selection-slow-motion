module

public import RigidityProof.LineIntegral

/-!
## Turning the two integral bounds into a state trace estimate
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

variable {L R t σ A B : ℝ}

theorem trace_rate {x p v l f h : H g} (hp : Model P) (hl : Dirichlet x l)
    (he : forwardR hp.geometry J 0 x p v l = f) :
    2*⟪x,v⟫_ℝ ≤ 2*pairSq x p + pairSq f h := by
  have hd := hl.energy hp.geometry
  have hf := real_inner_le_norm x f
  conv_lhs at hf => rw [← he,forwardR,zero_smul,zero_add,inner_add_right,inner_add_right,inner_sub_right]
  have hq := (neg_le_abs _).trans ((abs_real_inner_le_norm x (feedbackMap hp.geometry p)).trans
    (mul_le_mul_of_nonneg_left (feedbackMap_bound _ _) (norm_nonneg _)))
  unfold pairSq
  linarith only [hd,hf,hq,mul_nonneg (gap_pos hp.geometry).le (sq_nonneg ‖x‖),
    J.positive hp x,sq_nonneg (‖x‖-‖p‖),sq_nonneg (‖x‖-‖f‖),sq_nonneg ‖h‖,sq_nonneg ‖p‖]

theorem Forced.trace_bound (hp : Model P) (d : Forced hp.geometry J (-L) R x p u f h)
    (hl : LineEstimate hp.geometry J σ C) (hC : 0 ≤ C) (hL : 0 < L) (hR : L ≤ R)
    (hσ : σ ∈ Icc 0 (A/L)) (hx : x 0 = 0) (ht : t ∈ Icc 0 L) :
    ‖x t‖^2 ≤ (2*Real.exp A^4 * C + 1) *
      ∫ t, pairSq (trueForce hp.geometry u p f t) (h t) ∂dt (-L) R := by
  have hs := neg_nonpos.mpr hL.le
  have ht' := ht.2.trans hR
  have hsub := dt_mono hs ht'
  have hi := pair_integrable (dt_memLp d.cont.1 2) (dt_memLp d.cont.2 2)
  have hj := pair_integrable d.true_mem d.backward
  have hk := (hi.mono_measure hsub).const_mul (2:ℝ)
  obtain ⟨v,l,hv,he⟩ := d.forwardR
  have hh := (hv.primitive.restrict hs ht').energy_bound ht.1 (hk.add (hj.mono_measure hsub))
    (ae_mono hsub ((hv.2.2.2.and he).mono fun t h => trace_rate hp h.1 h.2))
  simp only [Pi.add_apply,hx,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sub_zero] at hh
  rw [integral_add hk (hj.mono_measure hsub),integral_const_mul] at hh
  have hu := (integral_mono_measure (dt_mono (le_refl (0:ℝ)) ht.2)
    (Eventually.of_forall fun _ => pairSq_nonneg _ _)
    (hi.mono_measure (dt_mono hs hR))).trans (d.initial_mass hl hC hL hR hσ)
  have hw := integral_mono_measure hsub (Eventually.of_forall fun _ => pairSq_nonneg _ _) hj
  linarith only [hh,hu,hw]

end Variation

end HeatRigidity
