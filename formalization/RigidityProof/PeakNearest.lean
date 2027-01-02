module

public import RigidityProof.PeakLine

/-!
## Vanishing of the normalized distance at every fixed time
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral Hamilton Metric

namespace WindowPeak
variable {S t r a : ℝ} {hp : Model P} {W : ℕ → WindowPeak hp S} {w : WindowPeak hp S}
  {b : H g} {X : ℝ → E g}

def nearby (w : WindowPeak hp S) (t : ℝ) :=
  (hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (w.y (w.c+t))).choose

theorem nearby_spec (w : WindowPeak hp S) (t : ℝ) :
    w.nearby t ∈ wells P ∧ infDist (w.y (w.c+t)) (wells P) = dist (w.y (w.c+t)) (w.nearby t) :=
  (hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (w.y (w.c+t))).choose_spec

def Y₀ (w : WindowPeak hp S) (t : ℝ) : E g :=
  Hamilton.scale P w.b w.amp (label P (w.nearby t))

def d (w : WindowPeak hp S) (t : ℝ) :=
  w.amp⁻¹ * infDist (w.y (w.c+t)) (wells P)

theorem near_dist (w : WindowPeak hp S) (t : ℝ) : dist (w.Y₀ t).1 (w.Z t).1 = w.d t := by
  change dist (w.amp⁻¹ • (w.nearby t-w.b)) (w.amp⁻¹ • (w.y (w.c+t)-w.b)) = _
  rw [dist_comm,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_inv,
    Real.norm_eq_abs,abs_of_pos w.pos,d,(w.nearby_spec t).2,dist_eq_norm]

theorem zero_dist (w : WindowPeak hp S) : ‖(w.Z 0).1‖ = w.d 0 := by
  change ‖w.amp⁻¹ • (w.y (w.c+0)-w.b)‖ = _
  rw [d,add_zero,w.near,dist_eq_norm,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos w.pos]

theorem osc (w : WindowPeak hp S) (s t : ℝ) :
    w.d t ≤ dist (w.Z t) (w.Z s) + w.d s := by
  have hv : dist (w.Z t).1 (w.Z s).1 ≤ dist (w.Z t) (w.Z s) := le_max_left .. 
  apply le_trans _ (add_le_add_left hv _)
  change w.d t ≤ dist (w.amp⁻¹ • (w.y (w.c+t)-w.b)) (w.amp⁻¹ • (w.y (w.c+s)-w.b)) + _
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_inv,
    Real.norm_eq_abs,abs_of_pos w.pos,d,d,← mul_add,← dist_eq_norm,(w.nearby_spec s).2]
  exact mul_le_mul_of_nonneg_left ((infDist_le_dist_of_mem (w.nearby_spec s).1).trans
    (dist_triangle _ _ _)) (inv_nonneg.mpr w.pos.le)

namespace Limit

theorem near_zero (h : Limit W b a X) (t : ℝ) :
    Tendsto (fun i => (W i).d t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hη : 0 < ε/5 := by positivity
  obtain ⟨δ,hδ,he⟩ := Metric.continuous_iff.mp h.cont t _ hη
  let r := t + min 1 (δ/2)
  have hr : t < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r-t ≤ 1 := by unfold r; rw [add_sub_cancel_left]; exact min_le_left ..
  have hh := h.path hr.le (subset_univ _)
  filter_upwards [h.data.hit hr hr' hη,Metric.tendstoUniformlyOn_iff.mp hh _ hη] with i hi hU
  obtain ⟨s,hs,hd⟩ := hi
  have h₁ : (W i).d s ≤ ε/5 := by
    rw [d,inv_mul_le_iff₀ (W i).pos,mul_comm]; exact hd
  have h₂ := he s (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have := hs.2; unfold r at this; linarith [min_le_right (1:ℝ) (δ/2)])
  have h₃ : dist ((W i).Z t) ((W i).Z s) < 3*(ε/5) := by
    have hv := hU t (left_mem_Icc.mpr hr.le)
    rw [dist_comm] at hv h₂
    exact lt_of_le_of_lt (dist_triangle4 _ (X t) (X s) _) (by
      simp only [Function.comp_apply] at hv hU
      linarith only [hv,h₂,hU s hs])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by rw [← near_dist]; exact dist_nonneg)]
  linarith only [(W i).osc s t,h₁,h₃,hε]

theorem start (h : Limit W b a X) : (X 0).1 = 0 := by
  apply tendsto_nhds_unique (h.point 0).fst_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [zero_dist] using h.near_zero 0

theorem nearby_limit (h : Limit W b a X) (t : ℝ) :
    Tendsto (fun i => ((W i).Y₀ t).1) atTop (𝓝 (X t).1) := by
  apply limit_close (h.point t).fst_nhds
  simp only [← dist_eq_norm,near_dist]
  exact h.near_zero t

end Limit
end WindowPeak

end HeatRigidity
