module

public import RigidityProof.LocalBlock

/-!
## A positive defect for late endpoints far from the well set
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton

namespace Coercive

variable {W : H g → ℝ} {A B C D S R L T M a d K s t δ μ ε τ η : ℝ}
  {x b c : H g} {hp : Model P} {X Y : ℝ → E g}
  {G y z p q : Path g} {u v : Input g}

theorem compact_window (hp : Model P) (hw : ValueLimit P W) (hT : 0 ≤ T)
    {U : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g}
    (hy : ∀ i, BoundedArc P S (1+T) (X i) (U i) (Y i))
    (he : ∀ i, HeatSelection.defect P W (U i) (Y i) 0 (1+T) ≤ Interpolation.mesh i) :
    ∃ x u y, BoundedBy x S ∧ StateBound y T (S*‖ones g‖) ∧ Calibrated P W T x u y ∧
      ∃ σ : ℕ → ℕ, Tendsto (fun i => Y (σ i) (1+T)) atTop (𝓝 (y T)) := by
  have ht := le_add_of_nonneg_right (a := (1:ℝ)) hT
  obtain ⟨C,hc⟩ := arc_cost hp S (1+T)
  obtain ⟨x,_,σ,hσ,hx⟩ := (gradientBall_compact hp.geometry _).tendsto_subseq
    (x := fun i => Y i 1) (fun i => (hy i).heat.smooth hp (hy i).initial.norm_le
      (hc (hy i)) one_pos ht)
  have hi (i) : BoundedArc P S T (Y (σ i) 1) (offset 1 (U (σ i))) (offset 1 (Y (σ i))) := by
    simpa only [add_sub_cancel_left] using (hy (σ i)).part hp zero_le_one ht le_rfl
  obtain ⟨D,hd⟩ := arc_cost hp S T
  have hh (i) : HeatSelection.defect P W (offset 1 (U (σ i))) (offset 1 (Y (σ i))) 0 T ≤
      Interpolation.mesh (σ i) := by
    have hv := ((hy (σ i)).heat.defect_le hp hw zero_le_one ht le_rfl le_rfl).trans (he _)
    rwa [defect_part _ _ _ _ 1 (1+T),add_sub_cancel_left] at hv
  obtain ⟨u,y,h,τ,_,hl⟩ := hw.calibrated_subseq hp (fun i => (hi i).heat) hx
    (fun i => hd (hi i)) (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop) hh
  refine ⟨x,u,y,BoundedBy.of_tendsto hx (fun i => (hi i).initial),?_,h,σ ∘ τ,
    hl.tendsto_at (right_mem_Icc.mpr hT)⟩
  intro t h'
  exact le_of_tendsto (hl.tendsto_at h').norm
    (Eventually.of_forall fun i => ((hi (τ i)).states t h').norm_le)

theorem far_endpoint (hp : Model P) (hw : ValueLimit P W) (h : prefixPower P W)
    (hS : 0 ≤ S) (hε : 0 < ε) :
    ∃ ℓ δ : ℝ, 1 ≤ ℓ ∧ 0 < δ ∧ ∀ {x : H g} {u : Input g} {y : Path g},
      BoundedArc P S ℓ x u y → HeatSelection.defect P W u y 0 ℓ ≤ δ →
      Metric.infDist (y ℓ) (wells P) ≤ ε := by
  obtain ⟨K,_,hk⟩ := calibrated_power hp hw h (mul_nonneg hS (norm_nonneg (ones g)))
  have hn : 0 < tailPower P := by unfold tailPower; omega
  have hl : Tendsto (fun T : ℝ => K/(1+T)^tailPower P) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hn.ne').comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_div_atTop _
  obtain ⟨T,hT,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (hl.eventually_lt_const hε)).exists
  refine ⟨1+T,?_⟩
  by_contra! hn'
  choose X U Y hy hd hi using fun i => hn' (Interpolation.mesh i)
    (le_add_of_nonneg_right hT) (Interpolation.mesh_pos i)
  obtain ⟨x,u,y,hx,hs,hc,σ,hh⟩ := compact_window hp hw hT hy hd
  obtain ⟨b,hb,hb'⟩ := hk hS hx hs hc
  have h₁ := Metric.infDist_le_dist_of_mem (x := y T) hb
  rw [dist_eq_norm] at h₁
  have h₂ := ge_of_tendsto (((Metric.continuous_infDist_pt (wells P)).tendsto _).comp hh)
    (Eventually.of_forall fun i => (hi (σ i)).le)
  exact (h₁.trans_lt ((hb' T (right_mem_Icc.mpr hT)).trans_lt he)).not_ge h₂

end Coercive

end HeatRigidity
