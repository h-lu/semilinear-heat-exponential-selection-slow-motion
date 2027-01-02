module

public import RigidityProof.Memory

/-!
## Uniform backward estimate with the memory term of Section 9
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {s T : ℝ} {b : H g} {y p v h : Path g} {u : Input g}

theorem shift_exp_integral {a : ℝ} (hs : s ≤ T) (ha : 0 < a) :
    (∫ r, Real.exp (-(a*(r-s))) ∂dt s T) ≤ 1/a := by
  rw [← part_integral]
  simpa only [add_sub_cancel_left] using exp_integral_le (sub_nonneg.mpr hs) ha

theorem Segment.memory_integral (hy : Segment P u y s T) (hp : Model P)
    (hb : b ∈ wells P) :
    (∫ r, Real.exp (-(lam g*(r-s))) * ‖y r-b‖ ∂dt s T) ≤
      7 * Cs P * enlarged P (‖y s-b‖^2 + memory P y u s T) * (2/lam g) := by
  let C := 7 * Cs P * enlarged P (‖y s-b‖^2 + memory P y u s T)
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (Cs_pos hp).le) (Real.sqrt_nonneg _)
  have hi := shift_exp_integral hy.order (half_pos (lam_pos hp.geometry))
  rw [one_div_div] at hi
  have hh := mul_le_mul_of_nonneg_left hi hc
  rw [← integral_const_mul] at hh
  refine le_trans ?_ hh
  apply integral_mono_ae (shift_weight ((hy.continuous.sub continuousOn_const).norm.integrableOn_Icc))
    (Continuous.integrableOn_Icc (by fun_prop))
  filter_upwards [dt_ae_closed s T] with r hr
  refine (mul_le_mul_of_nonneg_left (hy.weighted_motion hp hb hr) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,
    show -(lam g*(r-s))+lam g/2*(r-s) = -(lam g/2*(r-s)) by ring]

theorem Bounds.inverse_gap (hg : Allowed g) :
    1 / lam g ≤ Real.exp (μ₀ g) / (1 - Real.exp (-lam g)) := by
  rw [div_le_div_iff₀ (lam_pos hg) (exp_gap hg),one_mul]
  exact (show 1-Real.exp (-lam g) ≤ lam g by
    linarith only [Real.add_one_le_exp (-lam g)]).trans (le_mul_of_one_le_left (lam_pos hg).le
      (Real.one_le_exp_iff.mpr (μ₀_pos hg).le))

theorem Bounds.memory_size (hp : Model P) {W : ℝ} (hw : 0 ≤ W) :
    (D P * (7 * Cs P * enlarged P W * (2/lam g)))^2 ≤
      (Cw P - (Pm P)^2) * W := by
  have hl := lam_pos hp.geometry
  have h₀ := exp_gap hp.geometry
  have he := inverse_gap hp.geometry
  have e : (D P * (7 * Cs P * enlarged P W * (2/lam g)))^2 =
      (D P * Cs P / lam g)^2 * (196*(1+2/lam g)) * W := by
    unfold enlarged
    simp only [mul_pow,Real.sq_sqrt (show 0 ≤ (1+2/lam g)*W by positivity)]
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ hw
  have h : 196*(1+2/lam g) ≤ 507*(1+Real.exp (μ₀ g)/(1-Real.exp (-lam g))) := by
    rw [show 2/lam g=2*(1/lam g) by ring]
    linarith only [he,show 0 < 1/lam g by positivity]
  unfold Cw
  rw [show D P * Cv P / lam g = 13 * (D P * Cs P / lam g) by unfold Cv Cu; ring]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (D P * Cs P / lam g)),sq_nonneg (Pm P)]

theorem Segment.price_memory (hy : Segment P u y s T) (hp : Model P)
    (hb : b ∈ wells P) (hd : Derivatives s T p v h)
    (hc : ∀ r ∈ Icc s T, BoundedBy (y r) (Yc P))
    (he : ∀ᵐ r ∂dt s T, ∀ᵐ ξ ∂dx g, -v r ξ - h r ξ + deriv P.f (y r ξ) * p r ξ =
      source P (y r) ξ) (ht : p T = 0) :
    ‖p s - steadyPrice P b‖ ^ 2 ≤ 2 * Cw P * (‖y s-b‖^2 + memory P y u s T) := by
  let W := ‖y s-b‖^2 + memory P y u s T
  let J := D P * (7 * Cs P * enlarged P W * (2/lam g))
  let E := Real.exp (-(lam g*(T-s))) * Pm P
  have hh := backward_bound hp hb hy.order hd hy.continuous hc he
  rw [ht,zero_sub,norm_neg] at hh
  have hb' : ‖p s-steadyPrice P b‖ ≤ E+J := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (well_norms hp hb).1 (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (hy.memory_integral hp hb) (D_pos hp).le))
  have hμ : μ₀ g ≤ lam g/2 := min_le_right _ _
  have hl : μ₀ g ≤ 2*lam g := by linarith only [hμ,lam_pos hp.geometry]
  have hm : Real.exp (-(lam g*(T-s))) ^ 2 ≤ W := by
    rw [sq,← Real.exp_add]
    refine le_trans ?_ ((memory_ge P y u s T).trans (le_add_of_nonneg_left (sq_nonneg _)))
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hy.order)]
  have hi : E^2 ≤ W * (Pm P)^2 := by
    unfold E
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hj : J^2 ≤ (Cw P - (Pm P)^2) * W := memory_size hp ((sq_nonneg _).trans hm)
  change _ ≤ 2 * Cw P * W
  linarith only [hi,hj,sq_nonneg (E-J),pow_le_pow_left₀ (norm_nonneg _) hb' 2]

end HeatRigidity
