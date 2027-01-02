module

public import RigidityProof.TimeCut

/-!
## A right cutoff with first-order cancellation in the work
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

variable {A R : ℝ}

def feedback (hg : Allowed g) (p : Path g) : Input g := fun t => -cut (du_le_dx hg) (p t)

structure Approx (hg : Allowed g) (J : Linearized P b r) (R A : ℝ) (x p : Path g) : Prop where
  initial : x 0 = 0
  bound : ∀ t ∈ Icc 0 R, ‖x t‖ ≤ A ∧ ‖p t‖ ≤ A
  eq : ∃ f h, Piece hg J 0 R x p (feedback hg p) f h ∧
    (∫ t, pairSq (f t) (h t) ∂dt 0 R) ≤ 2*A^2/R^3

def right (R t : ℝ) := 1 - t/R

theorem right_deriv (R t : ℝ) :
    HasDerivAt (right R) (-R⁻¹) t := by
  simpa only [one_div] using! ((hasDerivAt_id' t).div_const R).const_sub 1

theorem right_estimate (hR : 1 ≤ R) (_hA : 0 ≤ A)
    {x p f h : H g} {c : ℝ} (hc : |c| ≤ 1)
    (hx : ‖x‖ ≤ A) (hp : ‖p‖ ≤ A) :
    pairSq (-R⁻¹ • x+c • f) (-(-R⁻¹ • p)+c • h) ≤ 4*((A/R)^2+R^2*pairSq f h) ∧
    -c^2*(⟪f,p⟫_ℝ + ⟪x,h⟫_ℝ) ≤ 4*((A/R)^2+R^2*pairSq f h) := by
  have hr := zero_lt_one.trans_le hR
  have h₁ (z : H g) (hz : ‖z‖ ≤ A) : ‖-R⁻¹ • z‖^2 ≤ (A/R)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have h₂ (z : H g) : ‖c • z‖^2 ≤ R^2*‖z‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc.trans hR) _)
      (sq_nonneg _)
  have hf := mul_nonneg (sq_nonneg R) (sq_nonneg ‖f‖)
  have hh := mul_nonneg (sq_nonneg R) (sq_nonneg ‖h‖)
  unfold pairSq
  constructor
  · have hv := add_norm_sq (-(-R⁻¹ • p)) (c • h)
    rw [norm_neg] at hv
    linarith only [hv,add_norm_sq (-R⁻¹ • x) (c • f),h₁ x hx,h₁ p hp,h₂ f,h₂ h,hf,hh]
  have hi := (abs_add_le ⟪f,p⟫_ℝ ⟪x,h⟫_ℝ).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))))
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg c)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,one_pow] at he
  have hy (z : H g) : 2*A*‖z‖ ≤ (A/R)^2 + R^2*‖z‖^2 := by
    have hu : A/R * (R*‖z‖) = A*‖z‖ := by field_simp
    linarith only [sq_nonneg (A/R-R*‖z‖),hu]
  apply (mul_le_of_le_one_left (abs_nonneg _) he).trans
  linarith only [hi,hy f,hy h,hf,hh,sq_nonneg (A/R)]

theorem Approx.pin (ha : Approx hg J R A x p) (hR : 1 ≤ R) (hA : 0 ≤ A) :
    ∃ u f h, Piece hg J 0 R (mult (right R) x) (mult (right R) p) u f h ∧
      Small hg 0 R (12*A^2/R) (mult (right R) x) (mult (right R) p) u f h := by
  obtain ⟨f,h,hd,he⟩ := ha.eq
  have hr := zero_lt_one.trans_le hR
  have hi := (pair_integrable hd.forward hd.backward).const_mul (R^2)
  have hj := ((integrable_const ((A/R)^2)).add hi).const_mul 4
  refine ⟨_,_,_,hd.mul continuous_const (right_deriv R),_,hj,?_,?_⟩
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const_mul,
      integral_const,dt_univ hr.le,sub_zero,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he (sq_nonneg R))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by field_simp; ring)
  filter_upwards [dt_ae_closed 0 R] with t ht
  have hc : |right R t| ≤ 1 := by
    unfold right
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr ht.2))]
    exact sub_le_self _ (div_nonneg ht.1 hr.le)
  simp only [mult,Pi.add_apply,Pi.neg_apply,feedback,work_zero]
  exact right_estimate hR hA hc (ha.bound t ht).1 (ha.bound t ht).2

end Variation

end HeatRigidity
