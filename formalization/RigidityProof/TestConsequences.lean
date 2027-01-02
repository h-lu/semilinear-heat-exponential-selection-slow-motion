module

public import RigidityProof.UniformDepth
public import RigidityProof.Observations

/-!
## Normalization, uniqueness and the implication to the initial observation
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k j : ℕ} {φ ψ W : H g → ℝ} {x b : H g} {R : ℝ}

theorem succeeds.initial (hs : succeeds P k φ) (hp : Model P) : initialObservation P :=
  depth_initial hp (hs.depth hp)

theorem succeeds.glb (hs : succeeds P k φ) (hp : Model P) (hb : b ∈ wells P) :
    IsGLB (excessValue P b '' Ioi 0) (φ b) := by
  obtain ⟨W,hw⟩ := hp.has_correction
  rw [hs.eq_value hp hw hb]
  exact value_glb hp (comparison_mean hp hs.1 hs.2.2.1) hw hb

theorem succeeds.unique (hs : succeeds P k φ) (hp : Model P) (hj : succeeds P j ψ) :
    EqOn φ ψ (wells P) :=
  fun _ hb => (hs.glb hp hb).unique (hj.glb hp hb)

theorem succeeds.single (hs : succeeds P k φ) (hp : Model P) (hb : b ∈ wells P)
    (hr : BoundedBy b R) : entranceLabels P k φ R b = {b} := by
  obtain ⟨W,hw⟩ := hp.has_correction
  exact steady_entrance hp (comparison_mean hp hs.1 hs.2.2.1) hw hs (hs.eq_value hp hw) hb hr

theorem succeeds.limit (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R) :
    Tendsto (excessValue P x) atTop (𝓝 (correction P k φ R x)) := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hm := comparison_mean hp hs.1 hs.2.2.1
  rw [correction_eq hp hm hw hs (hs.eq_value hp hw) hx]
  exact value_tendsto hm hw x

theorem succeeds.match_cost (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (h : matched P k φ R x) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      |excessValue P x T - correction P k φ R x| ≤ C * Real.exp (-c * T) := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hm := comparison_mean hp hs.1 hs.2.2.1
  have he := hs.eq_value hp hw
  rw [correction_eq hp hm hw hs he hx]
  obtain ⟨B,hB,hb⟩ := hs.match_upper hp hw (initial_nonneg hp.geometry hx)
  let L := 2*mass P k/(k:ℝ)*Real.exp (speed P k*delay g R)
  have hc := lt_min (speed_pos hp hs.1) (half_pos (priceRate_pos hp hs.1))
  refine ⟨max L B,_,hB.trans_le (le_max_right _ _),hc,?_⟩
  filter_upwards [eventually_ge_atTop (delay g R)] with T ht
  have hT := (delay_nonneg _ _).trans ht
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact (middle_lower hp hm hw hs.1 (comparison_congr he hs.2.2.1) hx ht).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hT)) (Real.exp_pos _).le
        (hB.le.trans (le_max_right _ _)))
  exact (hb T hT x hx h).trans (mul_le_mul (le_max_right _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hT))
    (Real.exp_pos _).le (hB.le.trans (le_max_right _ _)))

end HeatRigidity
