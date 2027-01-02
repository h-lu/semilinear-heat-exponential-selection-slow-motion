module

public import RigidityProof.RayPower

/-!
## Uniform continuity at the whole compact set of stationary starts
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton

variable {W : H g → ℝ} {T R S C s t : ℝ} {x b : H g} {hp : Model P}
  {U : ℕ → Input g} {Y Z : ℕ → Path g} {D : ℕ → ℝ} {A : ℕ → H g}
  {X : ℝ → E g}

theorem near_prefix (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (hS : 0 ≤ S) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {b x : H g} {X : ℝ → E g},
      b ∈ wells P → Ray hp W S x X → ‖x-b‖ ≤ δ → ∀ t ∈ Icc 0 T, ‖(X t).1-b‖ ≤ ε := by
  by_contra! hn
  choose B A F hb hf ha t ht he using fun i => hn _ (Interpolation.mesh_pos i)
  obtain ⟨b,hb',σ,hσ,hl⟩ := hp.wells_compact.tendsto_subseq hb
  have hx : Tendsto (A ∘ σ) atTop (𝓝 b) :=
    limit_close hl (squeeze_zero (fun _ => norm_nonneg _) (fun i => ha (σ i))
      (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop))
  choose U Y hy hu using fun i => (hf (σ i)).prefix_cal (T+1) (by positivity)
  obtain ⟨K,hk⟩ := hw.lipschitz hp (mul_nonneg hS (norm_nonneg (ones g)))
  obtain ⟨u,y,hc,τ,hτ,h⟩ := hw.calibrated_subseq hp (fun i => (hy i).state) hx
    (fun i => (hy i).rate hp hw ((hf _).state_norm (hu i)) hk)
    (tendsto_const_nhds (x := (0:ℝ))) (fun i => ((hy i).defect_zero hp hw le_rfl
      (by positivity) le_rfl).le)
  obtain ⟨i,hi,hj⟩ := ((Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε)).and
    ((Metric.tendsto_nhds.mp (hl.comp hτ.tendsto_atTop)) _ (half_pos hε))).exists
  let j := σ (τ i)
  have hi' := hi (t j) (Icc_subset_Icc_right (lt_add_one T).le (ht j))
  rw [hc.fixed hp hw hm hb' ((well_bound hp hb').mono (le_abs_self _)) (abs_nonneg _)
    (ht j).1 ((ht j).2.trans_lt (lt_add_one T)),Function.comp_apply,
    hu _ (Icc_subset_Icc_right (lt_add_one T).le (ht j)),dist_comm,dist_eq_norm] at hi'
  rw [dist_comm,dist_eq_norm] at hj
  exact (he j).not_ge ((norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    ((add_le_add hi'.le hj.le).trans_eq (add_halves _)))

theorem ray_near (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {b x : H g} {X : ℝ → E g},
      b ∈ wells P → Ray hp W S x X → ‖x-b‖ ≤ δ →
      ∀ t : ℝ, 0 ≤ t → ‖X t-label P b‖ ≤ ε := by
  obtain ⟨A,hA,ha⟩ := h _ hS
  obtain ⟨L,hL,hl⟩ := future_lip hp (size P S)
  have hpL := zero_lt_one.trans_le hL
  let d := ε/L/3
  have hd : 0 < d := by unfold d; positivity
  have hn : tailPower P ≠ 0 := by unfold tailPower; omega
  have hh : Tendsto (fun t : ℝ => A/(1+t)^tailPower P) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hn).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_div_atTop _
  obtain ⟨T,hT,hv⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hh.eventually_le_const hd)).exists
  obtain ⟨δ,hδ,hr⟩ := near_prefix hp hw hm hS hT hd
  refine ⟨δ,hδ,?_⟩
  intro b x X hb hx he t ht
  obtain ⟨c,_,hc⟩ := ha hx
  have hu (r) (hT' : T ≤ r) : ‖(X r).1-c‖ ≤ d :=
    (show ‖(X r).1-c‖ ≤ ‖X r-label P c‖ from le_max_left ..).trans
      ((hc _ (hT.trans hT')).trans ((div_le_div_of_nonneg_left hA.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _)).trans hv))
  have hj := hr hb hx he T (right_mem_Icc.mpr hT)
  rw [← mul_div_cancel₀ ε hpL.ne']
  refine hl (Y := fun _ => label P b) (d := ε/L) ht (by positivity) hx.arc
    (Arc.stationary (steady hp hb)) (fun r hh => ?_)
  refine ⟨box_mono (hx.bounded _ (ht.trans hh)) (le_max_left ..),mem_size hp hb S,?_⟩
  change ‖(X r).1-b‖ ≤ ε/L
  rcases le_total r T with hi|hi
  · exact (hr hb hx he r ⟨ht.trans hh,hi⟩).trans (by unfold d at *; linarith only [hd])
  have h₁ := hu _ le_rfl
  rw [norm_sub_rev] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    ((add_le_add (hu _ hi) ((norm_sub_le_norm_sub_add_norm_sub _ (X T).1 _).trans
      (add_le_add h₁ hj))).trans_eq (by unfold d; ring))

end Hamilton

end HeatRigidity
