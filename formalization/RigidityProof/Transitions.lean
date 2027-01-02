module

public import RigidityProof.Chart

/-!
## Translation and dimension of local charts
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace LocalChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Set E} {x : E} {d e : ℕ}

theorem dim_le (C : LocalChart M x d) (D : LocalChart M x e) : d ≤ e := by
  let p := fun z => D.π (C.f z-x)
  let q := fun z => C.π (D.f z-x)
  let A := D.π.comp (fderiv ℝ C.f 0)
  let B := C.π.comp (fderiv ℝ D.f 0)
  have hp : HasFDerivAt p A 0 :=
    D.π.hasFDerivAt.comp 0 ((C.smooth.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)
  have hq : HasFDerivAt q B (p 0) := by
    rw [show p 0 = 0 by simp [p,C.center]]
    exact C.π.hasFDerivAt.comp 0 ((D.smooth.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)
  have ht := C.smooth.continuousAt.tendsto
  rw [C.center] at ht
  have he : q ∘ p =ᶠ[𝓝 0] id := by
    filter_upwards [C.graph,ht.eventually D.covers] with z hz hy
    simp only [Function.comp_apply,q,p,hy hz.1,hz.2,id_eq]
  have hi := (hq.comp 0 hp).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq he)
  have ha : Function.Injective A := by
    apply Function.LeftInverse.injective (g := B)
    intro z
    rw [← ContinuousLinearMap.comp_apply,hi]
    rfl
  simpa [Coord] using LinearMap.finrank_le_finrank_of_injective (f := A.toLinearMap) ha

def coordinate (C : LocalChart M x d) (y : E) := C.π (y-x)

theorem coordinate_cont (C : LocalChart M x d) : Continuous C.coordinate :=
  C.π.continuous.comp (continuous_id.sub continuous_const)

theorem through (C : LocalChart M x d) : Tendsto C.coordinate (𝓝 x) (𝓝 0) := by
  simpa [coordinate] using C.coordinate_cont.tendsto x

theorem recenter (C : LocalChart M x d) :
    ∀ᶠ y in 𝓝[M] x, Nonempty (LocalChart M y d) := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [C.covers.eventually_nhds,C.through.eventually C.graph.eventually_nhds,
    C.through.eventually (C.smooth.eventually (by norm_num))] with y hy hg hs h
  let a := C.coordinate y
  let f := fun v => C.f (v+a)
  have ht := (continuous_id.add (continuous_const (y := a))).tendsto (0 : Coord d)
  change Tendsto (fun z => z+a) (𝓝 0) (𝓝 (0+a)) at ht
  rw [zero_add] at ht
  have hh : ContDiffAt ℝ 2 f 0 :=
    (show ContDiffAt ℝ 2 C.f (id (0 : Coord d)+a) by simpa [a] using hs).comp 0
      (contDiffAt_id.add contDiffAt_const)
  refine ⟨f,C.π,hh,by simpa [f,a,coordinate] using hy.self_of_nhds h,?_,?_⟩
  · filter_upwards [ht.eventually hg] with z hz
    refine ⟨hz.1,?_⟩
    change C.π (C.f (z+a)-y) = z
    rw [← sub_sub_sub_cancel_right _ _ x,map_sub,hz.2]
    exact add_sub_cancel_right _ _
  filter_upwards [hy] with z hz hz'
  simp only [f,a,coordinate,← map_add,sub_add_sub_cancel,hz hz']

theorem part (C : LocalChart M x d) :
    ∀ᶠ a in 𝓝 0, C.f a ∈ connectedComponentIn M x := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (C.graph.and (C.smooth.eventually (by norm_num)))
  have hi := (convex_ball (0 : Coord d) δ).isPreconnected.image C.f
    (fun z hz => (h z hz).2.continuousAt.continuousWithinAt)
  have hj := hi.subset_connectedComponentIn (x := x) (F := M)
    ⟨0,Metric.mem_ball_self hδ,C.center⟩ (by rintro _ ⟨z,hz,rfl⟩; exact (h z hz).1.1)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with a ha using hj ⟨a,ha,rfl⟩

def restrict (C : LocalChart M x d) : LocalChart (connectedComponentIn M x) x d :=
  ⟨C.f,C.π,C.smooth,C.center,C.part.and (C.graph.mono fun _ hz => hz.2),
    C.covers.mono fun _ h hy => h (connectedComponentIn_subset _ _ hy)⟩

theorem component_nhds (C : LocalChart M x d) :
    connectedComponentIn M x ∈ 𝓝[M] x := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [C.through.eventually C.part,C.covers] with y hy he h
  exact he h ▸ hy

end LocalChart

end HeatRigidity
