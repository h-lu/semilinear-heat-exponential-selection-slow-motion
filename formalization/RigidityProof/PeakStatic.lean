module

public import RigidityProof.PeakNearest

/-!
## Closedness of the scaled stationary set at varying labels and scales
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton Metric Bounds

namespace WindowPeak
variable {S t r a : ℝ} {hp : Model P} {W : ℕ → WindowPeak hp S} {w : WindowPeak hp S}
  {b : H g} {X : ℝ → E g}

theorem near_lip (w : WindowPeak hp S) (t r : ℝ) :
    ‖w.Y₀ t-w.Y₀ r‖ ≤ (1+d₀ P)*‖(w.Y₀ t).1-(w.Y₀ r).1‖ := by
  simp only [Y₀,Hamilton.scale,← smul_sub,sub_sub_sub_cancel_right,Prod.smul_fst,
    Prod.fst_sub,norm_smul]
  rw [mul_left_comm (1+d₀ P)]
  exact mul_le_mul_of_nonneg_left (label_bound hp (w.nearby_spec t).1 (w.nearby_spec r).1)
    (norm_nonneg _)

theorem near_bound (w : WindowPeak hp S) (t : ℝ) :
    ‖w.Y₀ t‖ ≤ (1+d₀ P)*‖(w.Y₀ t).1‖ := by
  simp only [Y₀,Hamilton.scale,Prod.smul_fst,Prod.fst_sub,norm_smul]
  rw [mul_left_comm (1+d₀ P)]
  exact mul_le_mul_of_nonneg_left (label_bound hp (w.nearby_spec t).1 w.well) (norm_nonneg _)

theorem near_graph (w : WindowPeak hp S) (t : ℝ) :
    Graph 0 (w.Y₀ t) (-Hamilton.force hp w.b w.amp (w.Y₀ t)) :=
  graph_scale hp w.well w.pos (steady hp (w.nearby_spec t).1)

theorem near_mem (w : WindowPeak hp S) (t : ℝ) :
    lift P w.b w.amp (w.Y₀ t) ∈ box g (size P 0) := by
  rw [Y₀,lift_scale w.pos]
  exact mem_size hp (w.nearby_spec _).1 _

theorem near_force (hp : Model P) : ∃ K : ℝ, 0 < K ∧ ∀ w : WindowPeak hp S, ∀ t,
    ‖Hamilton.force hp w.b w.amp (w.Y₀ t)‖ ≤ K*‖w.Y₀ t‖ := by
  obtain ⟨K,hK,he⟩ := force_estimate hp (size P 0)
  exact ⟨K,hK,fun w t => he w.pos (mem_size hp w.well _) (w.near_mem t)⟩

namespace Limit

theorem near_subseq (h : Limit W b a X) (t : ℝ) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    ∃ Y : E g, ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun i => (W (σ (τ i))).Y₀ t) atTop (𝓝 Y) := by
  obtain ⟨K,hK,he⟩ := near_force (S := S) hp
  have ht := ((h.nearby_limit t).comp hσ).norm.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨D,hD,hs⟩ := (compact hp.geometry).image_closedBall_subset_compact
    (K*((1+d₀ P)*(‖(X t).1‖+1)))
  have hv : ∀ᶠ i in atTop, (W (σ i)).Y₀ t ∈ D := by
    filter_upwards [ht] with i hi
    have hd := d₀_pos hp
    have hh := (graph_iff hp.geometry).mp ((W (σ i)).near_graph t)
    simp only [zero_apply,sub_zero] at hh
    apply hs
    refine ⟨_,?_,hh.symm⟩
    rw [mem_closedBall,dist_zero_right,norm_neg]
    exact (he _ _).trans (mul_le_mul_of_nonneg_left
      (((W (σ i)).near_bound t).trans (mul_le_mul_of_nonneg_left hi (by positivity))) hK.le)
  obtain ⟨Y,_,τ,hτ,hy⟩ := hD.tendsto_subseq' hv.frequently
  exact ⟨Y,τ,hτ,hy⟩

theorem near_closed (h : Limit W b a X) (t : ℝ) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {Y : E g} (hy : Tendsto (fun i => (W (σ i)).Y₀ t) atTop (𝓝 Y)) :
    Y.1 = (X t).1 ∧ Graph 0 Y (-Hamilton.force hp b a Y) ∧
      lift P b a Y ∈ label P '' wells P := by
  have hb := h.base.comp hσ
  have ha := h.amp.comp hσ
  have hi : ∀ᶠ i in atTop, (W (σ i)).b ∈ wells P := Eventually.of_forall fun _ => (W _).well
  refine ⟨tendsto_nhds_unique hy.fst_nhds ((h.nearby_limit t).comp hσ),?_,?_⟩
  · obtain ⟨K,hK,he⟩ := near_force (S := S) hp
    let δ := nashFactor g*(1+10*K)*(‖Y‖+1)
    have hd : 0 ≤ δ := by have := nashFactor_pos g; unfold δ; positivity
    have hm := hy.norm.eventually (ge_mem_nhds (lt_add_one _))
    refine Graph.limit hp.geometry (Eventually.of_forall fun i => (W (σ i)).near_graph t)
      hy (force_limit hp h.well hb hi ha hy (show 0 ≤ size P 0 from le_max_left ..) hd ?_).neg
    filter_upwards [hm] with i ht
    have hn := nashFactor_pos g
    exact ⟨(W _).pos,mem_size hp (W _).well _,(W _).near_mem t,
      (stationary_spatial hp.geometry ((W (σ i)).near_graph t) hK.le (he _ _)).mono
        (mul_le_mul_of_nonneg_left ht (by positivity))⟩
  apply (hp.wells_compact.image_of_continuousOn (label_cont hp)).isClosed.mem_of_tendsto
    (lift_limit hp h.well hb hi ha hy)
  filter_upwards with i
  exact ⟨_,((W (σ i)).nearby_spec t).1,(lift_scale (W (σ i)).pos).symm⟩

end Limit
end WindowPeak

end HeatRigidity
