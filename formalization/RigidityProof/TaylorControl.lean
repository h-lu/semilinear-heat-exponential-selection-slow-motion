module

public import RigidityProof.MemoryPrice

/-!
## Explicit coefficient in the first-variation bound on replays
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {x b : H g} {T : ℝ} {y z : Path g} {u : Input g}

theorem Bounds.taylor (hp : Model P) : TaylorBound P (Yc P) (M₂ P/2) := by
  intro a b ha hb
  let l := fun t : ℝ => a + t*(b-a)
  let w := fun t => P.f (l t) - t*(deriv P.f a * (b-a))
  let v := fun t => (deriv P.f (l t) - deriv P.f a)*(b-a)
  have hc := hp.smooth.continuous_deriv (by norm_num)
  have hi : Primitive 0 1 w v := Primitive.of_deriv_all
    (by unfold v l; fun_prop) (fun t => by
      have hl : HasDerivAt l (b-a) t := by
        simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (b-a)).const_add a)
      have h := ((hp.smooth.differentiable (by norm_num) (l t)).hasDerivAt.comp t hl).sub
        ((hasDerivAt_id' t).mul_const (deriv P.f a * (b-a)))
      simpa only [v,sub_mul,one_mul] using! h) zero_le_one
  have hh := hi.2 1 (right_mem_Icc.mpr zero_le_one)
  simp only [w,l,one_mul,zero_mul,add_zero,sub_zero,add_sub_cancel] at hh
  rw [show P.f b - P.f a - deriv P.f a * (b-a) = ∫ r, v r ∂dt 0 1 by linarith only [hh],
    ← Real.norm_eq_abs]
  have ht : Integrable (fun t : ℝ => t*(M₂ P * |b-a|^2)) (dt 0 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  refine (norm_integral_le_of_norm_le ht ?_).trans_eq ?_
  · filter_upwards [dt_ae_closed 0 1] with t h
    have he : |l t| ≤ Yc P := abs_le.mpr ((convex_Icc _ _).add_smul_sub_mem
      (abs_le.mp ha) (abs_le.mp hb) h)
    have hs := slope hp he ha
    rw [show l t - a = t*(b-a) by unfold l; ring,abs_mul,abs_of_nonneg h.1] at hs
    dsimp only [v]
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_eq (by ring)
  rw [integral_mul_const,dt_integral zero_le_one,integral_id]
  ring

theorem replay_integral (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b u z) :
    (∫ r, ‖y r-z r‖ ^ 2 ∂dt 0 T) ≤ ‖x-b‖ ^ 2 / (2*lam g) := by
  have hi := (hy.2.2.1.sub hz.2.2.1).norm.pow 2
  have he : Integrable (fun r => Real.exp (-(2*lam g*r))) (dt 0 T) :=
    Continuous.integrableOn_Icc (by fun_prop)
  refine (integral_mono_ae hi.integrableOn_Icc (he.mul_const (‖x-b‖ ^ 2)) ?_).trans ?_
  · filter_upwards [dt_ae_closed 0 T] with r hr
    have hh := sharp_contract hp hy hz hr
    rw [dist_eq_norm,dist_eq_norm] at hh
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    unfold lam
    congr 2
    ring
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (exp_integral_le hy.1
    (mul_pos two_pos (lam_pos hp.geometry))) (sq_nonneg _)).trans_eq ?_
  ring

theorem capped_replay (hp : Model P) (hy : Heat P T x u y) (hx : inCap P x)
    (hu : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ (scales P).cap) :
    ∀ r ∈ Icc 0 T, BoundedBy (y r) (Yc P) := by
  intro r hr
  have hc := zero_le_one.trans (cap_one hp)
  rw [show Yc P = cap P + H₀ g*cap P by unfold Yc; ring]
  exact sharp_bounded hp (hy.restrict hp.geometry hr.1 hr.2) hc (inCap_bound hx)
    (ae_mono (dt_mono le_rfl hr.2) hu) hc

end HeatRigidity
