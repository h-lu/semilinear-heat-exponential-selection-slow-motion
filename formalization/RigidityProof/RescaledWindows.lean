module

public import RigidityProof.Midpoint

/-!
## Uniform estimates on moving physical windows inside a rescaled interval
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {l r d ε T δ : ℝ} {y : ℕ → Path g} {Γ : Path g}

theorem rescale_geometry (hl : 0 < l) (hr : r < 1) (hd : 0 ≤ d)
    (ht : 0 < T) (h : (1+d)/T < min δ (min (l/2) ((1-r)/2))) (τ : ℝ) (hτ : τ ∈ Icc l r) :
    T*τ ∈ Icc 0 T ∧ 1 ≤ T*τ ∧ T*τ+1+d ≤ T ∧
    ∀ s ∈ Icc (spanStart (T*τ)) (T*τ+1+d), s/T ∈ Icc (l/2) ((1+r)/2) ∧ dist (s/T) τ < δ := by
  obtain ⟨hδ,hh,hh'⟩ := (show (1+d)/T < δ ∧ (1+d)/T < l/2 ∧ (1+d)/T < (1-r)/2 by
    simpa only [lt_min_iff] using h)
  have h₁ := (div_lt_iff₀' ht).mp hh
  have h₂ := (div_lt_iff₀' ht).mp hh'
  refine ⟨⟨mul_nonneg ht.le (hl.le.trans hτ.1),mul_le_of_le_one_right ht.le
    (hτ.2.trans hr.le)⟩,?_,?_,?_⟩
  · linarith only [h₁,hd,mul_le_mul_of_nonneg_left hτ.1 ht.le,mul_pos ht hl]
  · linarith only [h₂,mul_le_mul_of_nonneg_left hτ.2 ht.le,mul_pos ht (sub_pos.mpr hr)]
  intro s hs
  have hi : dist (s/T) τ ≤ (1+d)/T := by
    rw [Real.dist_eq,show s/T-τ = (s-T*τ)/T by field_simp,abs_div,abs_of_pos ht,
      div_le_div_iff_of_pos_right ht]
    exact abs_le.mpr ⟨by linarith only [show T*τ-1 ≤ s from (le_max_right _ _).trans hs.1,hd],
      by linarith only [hs.2]⟩
  obtain ⟨h₃,h₄⟩ := abs_le.mp (show |s/T-τ| ≤ (1+d)/T by rwa [← Real.dist_eq])
  exact ⟨⟨by linarith only [h₃,hh,hτ.1],by linarith only [h₄,hh',hτ.2]⟩,hi.trans_lt hδ⟩

theorem stateLimit.window {T : ℕ → ℝ} (h : stateLimit T y Γ)
    (hc : ContinuousOn Γ (Icc 0 1)) (ht : Tendsto T atTop atTop)
    (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) (hd : 0 ≤ d) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ τ ∈ Icc l r, T j*τ ∈ Icc 0 (T j) ∧ 1 ≤ T j*τ ∧
      T j*τ+1+d ≤ T j ∧ ∀ s ∈ Icc (spanStart (T j*τ)) (T j*τ+1+d),
      ‖y j s-Γ τ‖ ≤ ε := by
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (half_pos hε)
  have hi : Icc (l/2) ((1+r)/2) ⊆ Ioo (0:ℝ) 1 :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hu := Metric.tendstoUniformlyOn_iff.mp (h (by linarith) hi) _ (half_pos hε)
  filter_upwards [hu,ht.eventually (eventually_gt_atTop 0),
    (ht.const_div_atTop (1+d)).eventually_lt_const (lt_min hδ (lt_min
      (half_pos hl) (half_pos (sub_pos.mpr hr))))] with j hj hT hw
  intro τ hτ
  obtain ⟨h₁,h₂,h₃,hs⟩ := rescale_geometry hl hr hd hT hw τ hτ
  refine ⟨h₁,h₂,h₃,fun s h => ?_⟩
  obtain ⟨hs',hd'⟩ := hs s h
  have h₄ := he _ (Ioo_subset_Icc_self (hi hs')) _
    (Icc_subset_Icc hl.le hr.le hτ) hd'
  have h₅ := hj _ hs'
  rw [mul_div_cancel₀ _ hT.ne',dist_comm] at h₅
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans ((add_le_add h₅.le h₄.le).trans_eq (add_halves ε))

end HeatRigidity
