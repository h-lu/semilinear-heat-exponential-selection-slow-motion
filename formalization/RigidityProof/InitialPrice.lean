module

public import RigidityProof.ChargedCut

/-!
## Convergence of the initial price along optimizers from a well
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {s t η T : ℝ} {x b : H g} {y p : Path g} {u : Input g} {W : H g → ℝ}

theorem reverse_sup (hp : Model P) (hb : b ∈ wells P) (ha : Adjoint P T y p)
    (hc : ContinuousOn y (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hy : ∀ r ∈ Icc s t, BoundedBy (y r) (Yc P))
    (he : ∀ r ∈ Icc s t, ‖y r-b‖ ≤ η) :
    ‖p s - steadyPrice P b‖ ≤ Real.exp (-(lam g*(t-s))) * ‖p t-steadyPrice P b‖ +
      d₀ P * η := by
  obtain ⟨_,_,v,h,hd,hw⟩ := ha
  have hl := hc.mono (Icc_subset_Icc hs ht)
  apply (backward_bound hp hb hst (hd.restrict hs ht) hl hy
    (ae_mono (dt_mono hs ht) hw)).trans
  rw [d₀,div_mul_eq_mul_div,mul_div_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (D_pos hp).le
  have hη := (norm_nonneg _).trans (he s (left_mem_Icc.mpr hst))
  have hi := mul_le_mul_of_nonneg_right (shift_exp_integral hst (lam_pos hp.geometry)) hη
  rw [one_div,inv_mul_eq_div,← integral_mul_const] at hi
  refine le_trans ?_ hi
  apply integral_mono_ae (shift_weight ((hl.sub continuousOn_const).norm.integrableOn_Icc))
    (Continuous.integrableOn_Icc (by fun_prop))
  filter_upwards [dt_ae_closed s t] with r hr
  exact mul_le_mul_of_nonneg_left (he r hr) (Real.exp_pos _).le

theorem price_initial (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hb : b ∈ wells P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u y p, Optimal P T b u y → Adjoint P T y p →
      ‖p 0 - steadyPrice P b‖ < ε := by
  let M := Pc P * ‖ones g‖ + Pm P
  have hl := (taper_tendsto (lam_pos hp.geometry)).mul_const M
  rw [zero_mul] at hl
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hl.eventually_lt_const (half_pos hε))).exists
  rw [taper_right _ ht,neg_mul] at he
  have hd := d₀_pos hp
  obtain ⟨δ,N,hδ,_,hh⟩ := hw.near_fixed hp hm hb (inCap_bound (well_in_cap hp hb))
    (zero_le_one.trans (cap_one hp)) ht (div_pos (half_pos hε) hd)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop t] with T hN hT
  intro u y p ho ha
  have hc := capped_from_well hp ho hb
  have hu := hh hN (by simpa using hδ.le) ho
  have h₁ := reverse_sup hp hb ha ho.1.2.2.1 le_rfl ht hT
    (fun r hr => hc.Yc hp r ⟨hr.1,hr.2.trans hT⟩)
    (fun r hr => (dist_eq_norm (y r) b) ▸ (hu r hr).le)
  rw [sub_zero,mul_div_cancel₀ _ hd.ne'] at h₁
  have h₂ : ‖p t-steadyPrice P b‖ ≤ M := (norm_sub_le _ _).trans
    (add_le_add (hc.price hp ho.1 ha ⟨ht,hT⟩).norm_le (well_norms hp hb).1)
  linarith only [h₁,he,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(lam g*t))).le]

theorem upper_jet (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hb : b ∈ wells P) (hx : inCap P x) :
    W x ≤ charge W b (steadyPrice P b) x + L P * ‖x-b‖^2 := by
  choose u y ho hcost using fun n : ℕ => hp.optimal_exists (Nat.cast_nonneg n) b
  choose p ha using fun n => (capped_from_well hp (ho n) hb).adjoint hp (ho n).1
  have hl : Tendsto (fun n => p n 0) atTop (𝓝 (steadyPrice P b)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (price_initial hp hm hw hb hε)] with n hn
    rw [dist_eq_norm]
    exact hn _ _ _ (ho n) (ha n)
  have h₁ := ((value_tendsto hm hw x).sub (value_tendsto hm hw b)).comp
    tendsto_natCast_atTop_atTop
  have h₂ := (hl.inner tendsto_const_nhds (𝕜 := ℝ) (y := x-b)).add_const (remainder P * ‖x-b‖^2)
  have hr : remainder P ≤ L P := by linarith only [(L_budget hp).2.2.2.2,Cw_nonneg hp]
  have hh := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => by
    have h := replay_price hp (ho n).1 (capped_from_well hp (ho n) hb) (ha n) hx
    rw [hcost n] at h
    simp only [Function.comp_apply,excessValue,sub_sub_sub_cancel_right]
    exact h)
  unfold charge
  linarith only [hh,mul_le_mul_of_nonneg_right hr (sq_nonneg (‖x-b‖))]

end HeatRigidity
