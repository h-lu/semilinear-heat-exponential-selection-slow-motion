module

public import RigidityProof.VisitTimes

/-!
## A single representative on all windows of length √T
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {S C τ ε : ℝ} {Γ : Path g} {x : H g} {T : ℕ → ℝ}
  {u : ℕ → Input g} {y p : ℕ → Path g} {w : ℕ → Representative g}

theorem sqrt_short (ht : Tendsto T atTop atTop) {a b : ℝ} (hab : a < b) :
    ∀ᶠ j in atTop, T j * a + Real.sqrt (T j) < T j * b := by
  have h : Tendsto (fun j => (Real.sqrt (T j))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0),h.eventually_lt_const (sub_pos.mpr hab)]
    with j hj hh
  have hi : Real.sqrt (T j) = T j * (Real.sqrt (T j))⁻¹ := by
    conv_rhs => lhs; rw [← Real.sq_sqrt hj.le]
    field_simp
  linarith only [mul_lt_mul_of_pos_left hh hj,hi]

theorem fixed_interval (hc : ContinuousOn Γ (Icc 0 1)) (ht : τ ∈ Ioo 0 1)
    (hε : 0 < ε) : ∃ b ∈ Ioo τ 1, ∀ r ∈ Icc τ b, ‖Γ r-Γ τ‖ < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hc τ (Ioo_subset_Icc_self ht)) ε hε
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ht.2 (lt_add_of_pos_right τ hδ))
  refine ⟨b,⟨hb,(lt_min_iff.mp hb').1⟩,fun r hr => ?_⟩
  rw [← dist_eq_norm]
  apply h ⟨ht.1.le.trans hr.1,hr.2.trans (lt_min_iff.mp hb').1.le⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
  linarith only [hr.2,(lt_min_iff.mp hb').2]

theorem stateLimit.visit (h : stateLimit T y Γ) (hc : ContinuousOn Γ (Icc 0 1))
    (ht : Tendsto T atTop atTop) (hτ : τ ∈ Ioo 0 1) (hb : Γ τ ∈ wells P)
    {hp : Model P} (H : ∀ j, System hp (T j) x (u j) (y j) (p j) S)
    (hw : ∀ j, Represents (T j) (u j) (p j) (w j))
    (hC : 0 < C) (he : WindowEstimate hp S C) (hε : 0 < ε) :
    ∀ᶠ j in atTop, 0 ≤ T j*τ ∧ T j*τ+Real.sqrt (T j) ≤ T j ∧
      ∀ t ∈ Icc (T j*τ) (T j*τ+Real.sqrt (T j)),
        traceError P (y j) (p j) (w j) t (Γ τ) ≤ ENNReal.ofReal ε := by
  let η := ε/(3*C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d,hd,hd'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((exp_neg_tendsto (backRate_pos hp.geometry)).eventually_le_const hη)).exists
  obtain ⟨b,⟨hab,hb'⟩,hf⟩ := fixed_interval hc hτ hη
  filter_upwards [h.window hc ht hτ.1 hab.le hb' hd hη,sqrt_short ht hab,
    ht.eventually (eventually_gt_atTop 0)] with j hj hs hT
  refine ⟨mul_nonneg hT.le hτ.1.le,hs.le.trans (mul_le_of_le_one_right hT.le hb'.le),?_⟩
  intro t ht
  have ht' : t/T j ∈ Icc τ b :=
    ⟨(le_div_iff₀' hT).mpr ht.1,(div_le_iff₀' hT).mpr (ht.2.trans hs.le)⟩
  have hi := hj _ ht'
  rw [mul_div_cancel₀ _ hT.ne'] at hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  refine (he (H j) (hw j) hb h₁ (Or.inl h₂) hd h₃ (add_nonneg hη.le hη.le)
    (fun s hr => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h₄ s hr) (hf _ ht').le))).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd') hC.le).trans_eq
    (by unfold η; field_simp; ring)

end HeatRigidity
