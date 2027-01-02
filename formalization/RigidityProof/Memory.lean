module

public import RigidityProof.LongMotion

/-!
## The terminal memory and a pointwise estimate before averaging
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {s t r T : ℝ} {b : H g} {y : Path g} {u : Input g}

def memory (P : Problem g) (y : Path g) (u : Input g) (s T : ℝ) :=
  Real.exp (-(μ₀ g*(T-s))) +
    ∫ r, Real.exp (-(μ₀ g*(r-s))) * pairDistSq P (y r) (u r) ∂dt s T

theorem memory_ge (P : Problem g) (y : Path g) (u : Input g) (s T : ℝ) :
    Real.exp (-(μ₀ g*(T-s))) ≤ memory P y u s T :=
  le_add_of_nonneg_right (integral_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (pairDistSq_nonneg ..))

theorem memory_nonneg (P : Problem g) (y : Path g) (u : Input g) (s T : ℝ) :
    0 ≤ memory P y u s T := (Real.exp_pos _).le.trans (memory_ge ..)

theorem shift_weight {f : ℝ → ℝ} {k : ℝ} (hf : Integrable f (dt s t)) :
    Integrable (fun r => Real.exp (-(k*(r-s))) * f r) (dt s t) := by
  apply ((weighted_integrable (-k) hf).const_mul (Real.exp (k*s))).congr
  filter_upwards with r
  simp only [← mul_assoc,← Real.exp_add]
  ring_nf

theorem Segment.memory_bound (hy : Segment P u y s T) (hp : Model P) (ht : t ≤ T) :
    dissipation P y u s t ≤ Real.exp (μ₀ g*(t-s)) * memory P y u s T := by
  rw [← inv_mul_le_iff₀ (Real.exp_pos _),← Real.exp_neg,dissipation,← integral_const_mul]
  have hi := hy.integrable hp
  have hw := shift_weight (k := μ₀ g) hi
  have he := dt_mono (le_refl s) ht
  refine (integral_mono_ae ((hi.mono_measure he).const_mul _) (hw.mono_measure he) ?_).trans
    ((integral_mono_measure he (Eventually.of_forall fun _ =>
      mul_nonneg (Real.exp_pos _).le (pairDistSq_nonneg ..)) hw).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le))
  filter_upwards [dt_ae_closed s t] with r hr
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) (μ₀_pos hp.geometry).le)))
      (pairDistSq_nonneg ..)

theorem stretch_factor (hg : Allowed g) {d : ℝ} (hd : 0 ≤ d) :
    (d+1) * Real.exp (μ₀ g*d) ≤ (1+2/lam g) * Real.exp (lam g*d) := by
  have hl := lam_pos hg
  have h₀ := Real.add_one_le_exp (lam g/2*d)
  have h₁ := Real.one_le_exp_iff.mpr (mul_nonneg (half_pos hl).le hd)
  have h₂ : d ≤ 2/lam g * Real.exp (lam g/2*d) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith only [h₀]
  refine (mul_le_mul (show d+1 ≤ (1+2/lam g)*Real.exp (lam g/2*d) by
    linarith only [h₁,h₂]) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show μ₀ g ≤ lam g/2 from min_le_right ..) hd)) (Real.exp_pos _).le
        (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show lam g/2*d+lam g/2*d = lam g*d by ring]

def enlarged (_P : Problem g) (z : ℝ) := Real.sqrt ((1+2/lam g)*z)

theorem Segment.weighted_motion (hy : Segment P u y s T) (hp : Model P)
    (hb : b ∈ wells P) (ht : t ∈ Icc s T) :
    ‖y t-b‖ ≤ 7 * Cs P * enlarged P (‖y s-b‖^2 + memory P y u s T) *
      Real.exp (lam g/2*(t-s)) := by
  have hc := Cs_pos hp
  have hl := lam_pos hp.geometry
  have hd := sub_nonneg.mpr ht.1
  have hm := memory_nonneg P y u s T
  let W := ‖y s-b‖^2 + memory P y u s T
  have hw : 0 ≤ W := by unfold W; positivity
  let Z := enlarged P W * Real.exp (lam g/2*(t-s))
  have hz : 0 ≤ Z := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have he : Z ^ 2 = (1+2/lam g)*Real.exp (lam g*(t-s))*W := by
    unfold Z enlarged
    rw [mul_pow,Real.sq_sqrt (by positivity),sq (Real.exp _),← Real.exp_add,
      show lam g/2*(t-s)+lam g/2*(t-s) = lam g*(t-s) by ring]
    ring
  have h₁ : ‖y s-b‖ ≤ Z := by
    apply le_of_sq_le_sq _ hz
    rw [he]
    exact (le_add_of_nonneg_right hm).trans (le_mul_of_one_le_left hw
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (Real.one_le_exp_iff.mpr (mul_nonneg hl.le hd))))
  have h₂ : Real.sqrt ((t-s+1)*(2*dissipation P y u s t)) ≤ 3/2 * Z := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hh := (hy.memory_bound hp ht.2).trans (mul_le_mul_of_nonneg_left
      (show memory P y u s T ≤ W from le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le)
    have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ t-s+1 by positivity)
    rw [← mul_assoc] at ha
    have he' := ha.trans (mul_le_mul_of_nonneg_right (stretch_factor hp.geometry hd) hw)
    rw [← he] at he'
    linarith only [he',sq_nonneg Z]
  apply ((hy.part hp.geometry le_rfl ht.1 ht.2).long hp hb).trans
  rw [mul_assoc _ (enlarged ..)]
  change _ ≤ 7 * Cs P * Z
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₂ hc.le]

end HeatRigidity
