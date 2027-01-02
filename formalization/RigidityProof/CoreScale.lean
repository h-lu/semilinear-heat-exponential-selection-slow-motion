module

public import RigidityProof.Selection

/-!
## Logarithmic truncation at a prescribed dissipation scale
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {T R a d : ℝ}

def width (P : Problem g) (k : ℕ) (a T : ℝ) :=
  (Real.log T + Real.log (mass P k/a)) / depthRate P k

theorem width_tendsto (hp : Model P) (hk : 8 ≤ k) (a : ℝ) :
    Tendsto (width P k a) atTop atTop :=
  (tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop).atTop_div_const
    (depthRate_pos hp hk)

theorem width_ratio (P : Problem g) (k : ℕ) (a : ℝ) :
    Tendsto (fun T : ℝ => width P k a T / T) atTop (𝓝 0) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
    (tendsto_id.const_div_atTop (Real.log (mass P k/a)))).div_const (depthRate P k)
  simpa only [width,div_right_comm _ (depthRate P k),add_div,id_eq,zero_add,zero_div] using ht

theorem width_eq (hp : Model P) (hk : 8 ≤ k) (ha : 0 < a) (ht : 0 < T) :
    mass P k * Real.exp (-(depthRate P k*width P k a T)) = a/T := by
  have hm := zero_lt_one.trans_le (mass_one hp hk)
  rw [width,mul_div_cancel₀ _ (depthRate_pos hp hk).ne',Real.exp_neg,Real.exp_add,
    Real.exp_log ht,Real.exp_log (div_pos hm ha)]
  field_simp

theorem width_small (P : Problem g) (k : ℕ) (a d : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, d + width P k a T ≤ T*r := by
  have hi := (tendsto_id.const_div_atTop d).add (width_ratio P k a)
  rw [zero_add] at hi
  filter_upwards [hi.eventually_le_const hr,eventually_gt_atTop (0:ℝ)] with T ht hT
  rw [mul_comm]
  exact (div_le_iff₀ hT).mp (by rwa [add_div])

theorem core_fits (hp : Model P) (hk : 8 ≤ k) (a R : ℝ) :
    ∀ᶠ T : ℝ in atTop, 2 ≤ width P k a T ∧ wide P (width P k a T) ∧
      delay g R + 3*width P k a T ≤ T := by
  have hi := width_tendsto hp hk a
  filter_upwards [hi.eventually (eventually_ge_atTop 2),hi.eventually (eventually_wide hp),
    width_small P k a (delay g R) (by norm_num : (0:ℝ)<1/3)] with T h hw ht
  exact ⟨h,hw,by linarith only [ht,delay_nonneg g R]⟩

def coreError (P : Problem g) (k : ℕ) (a T : ℝ) :=
  reach P k * Real.exp (-speed P k*(width P k a T-1))

theorem coreError_tendsto (hp : Model P) (hk : 8 ≤ k) (a : ℝ) :
    Tendsto (coreError P k a) atTop (𝓝 0) := by
  have hi := (exp_neg_tendsto (speed_pos hp hk)).comp
    (tendsto_atTop_add_const_right _ (-1) (width_tendsto hp hk a))
  unfold coreError
  simpa only [mul_zero,sub_eq_add_neg,Function.comp_def] using hi.const_mul (reach P k)

end HeatRigidity
