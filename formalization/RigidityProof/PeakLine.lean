module

public import RigidityProof.PeakBounds

/-!
## Limit lines of normalized windows and the centered normalization
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton Metric

namespace WindowPeak
variable {S L t a : ℝ} {hp : Model P} {W : ℕ → WindowPeak hp S} {b : H g} {X : ℝ → E g}

structure Limit (W : ℕ → WindowPeak hp S) (b : H g) (a : ℝ) (X : ℝ → E g) : Prop where
  data : flat W
  well : b ∈ wells P
  base : Tendsto (WindowPeak.b ∘ W) atTop (𝓝 b)
  amp : Tendsto (WindowPeak.amp ∘ W) atTop (𝓝 a)
  path : OnIntervals univ (Z ∘ W) X

theorem flat.limit (h : flat W) :
    ∃ (W' : ℕ → WindowPeak hp S), ∃ b a X, Limit W' b a X := by
  obtain ⟨B,hB,hb⟩ := joint_bdd hp S
  have hi : ∀ᶠ i in atTop, (W i).amp ∈ Icc 0 B := by
    filter_upwards [h.1 1] with i hi
    have ht := hi.range (show (0:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    rw [add_zero] at ht
    exact ⟨(W i).pos.le,by rw [← (W i).center]; exact hb (W i).sys _ ht⟩
  obtain ⟨a,_,σ,hσ,ha⟩ := isCompact_Icc.tendsto_subseq' hi.frequently
  obtain ⟨b,hb,τ,hτ,hl⟩ := hp.wells_compact.tendsto_subseq (fun i => (W (σ i)).well)
  obtain ⟨ρ,hρ,X,hx⟩ := (h.subseq (hσ.comp hτ)).compact
  exact ⟨_,b,a,X,h.subseq ((hσ.comp hτ).comp hρ),hb,hl.comp hρ.tendsto_atTop,
    ha.comp (hτ.comp hρ).tendsto_atTop,hx⟩

namespace Limit

theorem point (h : Limit W b a X) (t : ℝ) :
    Tendsto (fun i => (W i).Z t) atTop (𝓝 (X t)) := h.path.pointwise (mem_univ _)

theorem norm (h : Limit W b a X) (t : ℝ) : ‖X t‖ ≤ C P*(1+|t|) :=
  le_of_tendsto (h.point t).norm ((h.data.1 |t|).mono fun _ hi => hi.norm (abs_le.mp le_rfl))

theorem one (h : Limit W b a X) : 1 ≤ ‖X 0‖ :=
  ge_of_tendsto (h.point _).norm (Eventually.of_forall fun i => (W i).norm_center)

theorem interval (h : Limit W b a X) (hL : 0 ≤ L) :
    Arc 0 (Icc (-L) L) X (Hamilton.force hp b a ∘ X) ∧
    ∀ t ∈ Icc (-L) L, lift P b a (X t) ∈ box g (size P |S|) := by
  obtain ⟨R,M,hR,hM,he⟩ := h.data.bounds (show 0 < L+1 by linarith)
  have hn := nashFactor_pos g
  have hi : Icc (-L) L ⊆ Icc (-(L+1)) (L+1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hr : 0 ≤ size P |S| := (abs_nonneg _).trans (le_max_left ..)
  refine arc_limit hp h.well h.base (fun i => (W i).well) h.amp (fun i => (W i).pos) hr
    (show 0 ≤ smoothSize g R M by unfold smoothSize; positivity) isCompact_Icc
    (h.path (by linarith : -L ≤ L) (subset_univ _)) ?_
  filter_upwards [h.data.1 L,he] with i ha he
  refine ⟨he.1.mono hi,mem_size hp (W i).well _,fun t ht => ⟨ha.mem ht,?_⟩⟩
  have ht' : Icc (t-1) (t+1) ⊆ Icc (-(L+1)) (L+1) :=
    Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
  exact he.1.spatial hp.geometry ht' hM (fun _ ht => he.2.1 _ (ht' ht))
    (fun _ ht => by simpa [total] using he.2.2 _ (ht' ht))

theorem arc (h : Limit W b a X) : Arc 0 univ X (Hamilton.force hp b a ∘ X) := by
  apply Arc.of_windows
  intro r
  exact (h.interval (abs_nonneg r)).1.mono
    (Icc_subset_Icc (neg_le_neg (le_abs_self _)) (le_abs_self _))

theorem mem (h : Limit W b a X) (t : ℝ) :
    lift P b a (X t) ∈ box g (size P |S|) :=
  (h.interval (abs_nonneg t)).2 _ (abs_le.mp le_rfl)

theorem cont (h : Limit W b a X) : Continuous X := continuousOn_univ.mp h.arc.cont

end Limit

end WindowPeak

end HeatRigidity
