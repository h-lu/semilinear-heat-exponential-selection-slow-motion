module

public import RigidityProof.Transitions

/-!
## Compact components and boundaryless embedded charts
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Set E} {x : E} {d : E → ℕ}

theorem chart_components (hm : IsCompact M) (hd : ∀ x ∈ M, Nonempty (LocalChart M x (d x))) :
    (connectedComponentIn M '' M).Finite := by
  obtain ⟨s,_,hs⟩ := hm.elim_nhdsWithin_subcover (connectedComponentIn M)
    (fun y hy => (hd y hy).some.component_nhds)
  refine (s.finite_toSet.image (connectedComponentIn M)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨h,he⟩ := mem_iUnion.mp hy
  exact ⟨y,h,connectedComponentIn_eq he⟩

omit [InnerProductSpace ℝ E] in
theorem compact_component (hm : IsCompact M) (hx : x ∈ M) :
    IsCompact (connectedComponentIn M x) := by
  refine hm.of_isClosed_subset (isClosed_of_closure_subset ?_) (connectedComponentIn_subset _ _)
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx)) (closure_minimal
      (connectedComponentIn_subset _ _) hm.isClosed)

theorem chart_dimensions (hd : ∀ x ∈ M, Nonempty (LocalChart M x (d x))) :
    ContinuousOn d M := by
  intro x hx
  apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
  filter_upwards [(hd x hx).some.recenter,self_mem_nhdsWithin] with y hy hy'
  exact le_antisymm ((hd y hy').some.dim_le hy.some) (hy.some.dim_le (hd y hy').some)

theorem component_charts (hd : ∀ x ∈ M, Nonempty (LocalChart M x (d x)))
    (hx : x ∈ M) (y : E) (hy : y ∈ connectedComponentIn M x) :
    Nonempty (LocalChart (connectedComponentIn M x) y (d x)) := by
  have he := isPreconnected_connectedComponentIn.constant
    ((chart_dimensions hd).mono (connectedComponentIn_subset M x))
    (mem_connectedComponentIn hx) hy
  rw [connectedComponentIn_eq hy,he]
  exact ⟨(hd y (connectedComponentIn_subset M x hy)).some.restrict⟩

theorem chart_embedding {A : Set (H g)} {n : ℕ}
    (hd : ∀ x ∈ A, Nonempty (LocalChart A x n)) : embedded A := by
  refine ⟨n,fun x hx => ?_⟩
  let C := (hd x hx).some
  obtain ⟨O,hO,ho,hxO⟩ := mem_nhds_iff.mp C.covers
  have ht := C.smooth.continuousAt.tendsto
  rw [C.center] at ht
  obtain ⟨V,hV,hv,hz⟩ := mem_nhds_iff.mp ((C.graph.and
    (C.smooth.eventually (by norm_num))).and (ht.eventually (ho.eventually_mem hxO)))
  refine ⟨O ∩ C.coordinate ⁻¹' V,V,C.f,C.π,ho.inter (hv.preimage C.coordinate_cont),
    ⟨hxO,by simpa [LocalChart.coordinate] using hz⟩,hv,hz,C.center,
    fun a ha => (hV ha).1.2.contDiffWithinAt,fun a ha => (hV ha).1.1.2,?_⟩
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(hV ha).1.1.1,(hV ha).2,show C.π (C.f a-x) ∈ V by rw [(hV ha).1.1.2]; exact ha⟩
  rintro ⟨hy,hyO,hyV⟩
  exact ⟨_,hyV,hO hyO hy⟩

theorem steady_geometry (hp : Model P) {k : ℕ} {φ : H g → ℝ} (hk : 8 ≤ k)
    (hc : comparison P k φ) : steadyGeometry P := by
  have hd := fun b hb => Elliptic.well_chart hp hk hc (b := b) hb
  refine ⟨chart_components hp.wells_compact hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨compact_component hp.wells_compact hx,chart_embedding (component_charts hd hx)⟩

end HeatRigidity
