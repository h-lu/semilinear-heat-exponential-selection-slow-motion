module

public import RigidityProof.LayerErrors

/-!
## Identifying the component by paths in shrinking neighborhoods

Compactness suffices here even before any manifold theorem is used.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {M : Set (H g)} {b c : H g}

def Link (M : Set (H g)) (b c : H g) (ε : ℝ) : Prop :=
  ∃ S : Set (H g), IsPreconnected S ∧ b ∈ S ∧
    (∀ x ∈ S, Metric.infDist x M ≤ ε) ∧ ∃ x ∈ S, dist x c ≤ ε

theorem link_component (hm : IsCompact M) (hb : b ∈ M) (hc : c ∈ M)
    (hl : ∀ ε : ℝ, 0 < ε → Link M b c ε) : c ∈ connectedComponentIn M b := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp hm
  rw [connectedComponentIn_eq_image hb]
  refine ⟨⟨c,hc⟩,?_,rfl⟩
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter]
  rintro ⟨A,hA,ha⟩
  change (⟨c,hc⟩ : M) ∈ A
  by_contra h
  have h₁ := hA.isClosed.isCompact.image (continuous_subtype_val (p := (· ∈ M)))
  have h₂ := hA.compl.isClosed.isCompact.image (continuous_subtype_val (p := (· ∈ M)))
  have hh : Disjoint (Subtype.val '' A) (Subtype.val '' (Aᶜ : Set M)) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy ((Subtype.ext he : y=x).symm ▸ hx)
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := normal_separation h₁.isClosed h₂.isClosed hh
  have hs : M ⊆ U ∪ V := by
    intro x hx
    by_cases h : (⟨x,hx⟩ : M) ∈ A
    · exact Or.inl (hu ⟨⟨x,hx⟩,h,rfl⟩)
    exact Or.inr (hv ⟨⟨x,hx⟩,h,rfl⟩)
  obtain ⟨δ,hδ,hs'⟩ := hm.exists_thickening_subset_open (hU.union hV) hs
  obtain ⟨η,hη,he⟩ := Metric.isOpen_iff.mp hV c (hv ⟨⟨c,hc⟩,h,rfl⟩)
  obtain ⟨S,hS,hb',hj,x,hx,ht⟩ := hl _ (half_pos (lt_min hδ hη))
  have hi : S ⊆ U ∪ V := fun y hy => hs' ((Metric.mem_thickening_iff_infDist_lt ⟨b,hb⟩).mpr
    ((hj y hy).trans_lt ((half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _))))
  have hx' := hS.subset_left_of_subset_union hU hV hd hi
    ⟨b,hb',hu ⟨⟨b,hb⟩,ha,rfl⟩⟩ hx
  exact disjoint_left.mp hd hx' (he (Metric.mem_ball.mpr
    (ht.trans_lt ((half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)))))

theorem compact_link_min (hm : IsCompact M) (hb : b ∈ M) {f : H g → ℝ}
    (hf : ContinuousOn f M)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ c ∈ M, Link M b c ε ∧ f c ≤ ε) :
    ∃ c ∈ connectedComponentIn M b, c ∈ M ∧ f c ≤ 0 := by
  choose C hC hL he using fun n => hl _ (Interpolation.mesh_pos n)
  obtain ⟨c,hc,σ,hσ,ht⟩ := hm.tendsto_subseq hC
  have hh := Interpolation.mesh_tendsto.comp hσ.tendsto_atTop
  have hv := (hf c hc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,
    (Eventually.of_forall fun n => hC (σ n))⟩)
  refine ⟨c,link_component hm hb hc ?_,hc,le_of_tendsto_of_tendsto hv hh
    (Eventually.of_forall fun n => he (σ n))⟩
  intro ε hε
  obtain ⟨n,hn,hn'⟩ := ((hh.eventually_lt_const (half_pos hε)).and
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))).exists
  simp only [Function.comp_apply] at hn hn'
  obtain ⟨S,hS,hb',hd,x,hx,hx'⟩ := hL (σ n)
  exact ⟨S,hS,hb',fun y hy => (hd y hy).trans (by linarith only [hn,hε]),x,hx,
    (dist_triangle x (C (σ n)) c).trans (by linarith only [hn,hn',hx'])⟩

end HeatRigidity
