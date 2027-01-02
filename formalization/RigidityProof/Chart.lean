module

public import RigidityProof.KernelGraph

/-!
## Finite-dimensional local coordinates with a linear inverse
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Set E} {x : E} {d : ℕ}

structure LocalChart (M : Set E) (x : E) (d : ℕ) where
  f : Coord d → E
  π : E →L[ℝ] Coord d
  smooth : ContDiffAt ℝ 2 f 0
  center : f 0 = x
  graph : ∀ᶠ a in 𝓝 0, f a ∈ M ∧ π (f a - x) = a
  covers : ∀ᶠ y in 𝓝 x, y ∈ M → f (π (y-x)) = y

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem split_derivative {A : F →L[ℝ] E} (ha : Function.Injective A) :
    ∃ π : E →L[ℝ] F, ∀ z, π (A z) = z := by
  let e := (LinearEquiv.ofInjective (A : F →ₗ[ℝ] E) ha).toContinuousLinearEquiv
  let S := (A : F →ₗ[ℝ] E).range
  refine ⟨(e.symm : S →L[ℝ] F).comp S.orthogonalProjectionOnto,fun z => ?_⟩
  change e.symm (S.orthogonalProjectionOnto ↑(e z)) = z
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.symm_apply_apply]

theorem local_chart_aux {f : Coord d → E} {A : Coord d →L[ℝ] E} {q : E → Coord d}
    (hf : ContDiffAt ℝ 2 f 0) (hd : HasFDerivAt f A 0) (ha : Function.Injective A)
    (hx : f 0 = x) (hm : ∀ᶠ z in 𝓝 0, f z ∈ M)
    (hq : Tendsto q (𝓝[M] x) (𝓝 0)) (he : ∀ᶠ y in 𝓝[M] x, f (q y) = y) :
    Nonempty (LocalChart M x d) := by
  obtain ⟨π,hπ⟩ := split_derivative ha
  let H := fun z => π (f z-x)
  have hh : ContDiffAt ℝ 2 H 0 := π.contDiff.contDiffAt.comp _ (hf.sub contDiffAt_const)
  have hi : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ (Coord d) : Coord d →L[ℝ] Coord d) 0 := by
    have hl := π.hasFDerivAt.comp 0 (hd.sub_const x)
    rwa [show π.comp A = (ContinuousLinearEquiv.refl ℝ (Coord d) : Coord d →L[ℝ] Coord d)
      from ContinuousLinearMap.ext hπ] at hl
  obtain ⟨i,hi,hi₀,h₁,h₂⟩ := local_diffeo hh hi
  rw [show H 0 = 0 by simp [H,hx]] at hi hi₀ h₁
  have ht := hi.continuousAt.tendsto
  rw [hi₀] at ht
  refine ⟨f ∘ i,π,(show ContDiffAt ℝ 2 f (i 0) by rwa [hi₀]).comp 0 hi,
    by simp [hi₀,hx],(ht.eventually hm).and h₁,?_⟩
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [hq.eventually h₂,he] with y hy hy'
  simp only [H,hy'] at hy
  rw [Function.comp_apply,hy,hy']

theorem local_chart {f : F → E} {A : F →L[ℝ] E} {q : E → F}
    (hf : ContDiffAt ℝ 2 f 0) (hd : HasFDerivAt f A 0) (ha : Function.Injective A)
    (hx : f 0 = x) (hm : ∀ᶠ z in 𝓝 0, f z ∈ M)
    (hq : Tendsto q (𝓝[M] x) (𝓝 0)) (he : ∀ᶠ y in 𝓝[M] x, f (q y) = y) :
    Nonempty (LocalChart M x (Module.finrank ℝ F)) := by
  let e : Coord (Module.finrank ℝ F) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [Coord])
  have ht := e.continuous.tendsto 0
  rw [map_zero] at ht
  have hu := e.symm.continuous.tendsto 0
  rw [map_zero] at hu
  refine local_chart_aux (f := f ∘ e) (q := e.symm ∘ q)
    ((show ContDiffAt ℝ 2 f (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt)
    ((show HasFDerivAt f A (e 0) by rwa [map_zero]).comp 0 e.hasFDerivAt)
    (ha.comp e.injective) (by simp [hx]) (ht.eventually hm) (hu.comp hq) ?_
  simpa using he


theorem Elliptic.well_chart (hp : Model P) {k : ℕ} {φ : H g → ℝ} (hk : 8 ≤ k)
    (hc : comparison P k φ) {b : H g} (hb : b ∈ wells P) :
    Nonempty (LocalChart (wells P) b (Module.finrank ℝ (kernel hp (steadyInput P b)))) := by
  let u := steadyInput P b
  let N := kernel hp u
  have hi {y : H g} (hy : y ∈ wells P) :
      state hp (steadyInput P y) = y ∧ objective hp (steadyInput P y) = m P := by
    have he := state_eq hp (steadyInput_mem hy).1
    exact ⟨he,(minimizes_iff hp _).mpr (by rw [he]; exact steadyInput_mem hy)⟩
  obtain ⟨f,hf,hd,hf₀,hm,he⟩ := kernel_graph N rfl (regular hp u) (objective_deriv hp)
    (hi hb).2 (positive_index hk) (fun _ => stationary hp) (local_growth hp hk hc (hi hb).2)
    (grad_smooth hp) (grad_deriv hp u)
  let q := fun y => N.orthogonalProjectionOnto (steadyInput P y-u)
  have ht : Tendsto q (𝓝[wells P] b) (𝓝 0) := by
    have hh := (N.orthogonalProjectionOnto.continuous.tendsto _).comp
      (((steadyInput_cont hp) b hb).tendsto.sub_const u)
    simpa [q,u,Function.comp_def] using hh
  have hh : Function.Injective N.subtypeL := fun _ _ h => Subtype.ext h
  refine local_chart (f := state hp ∘ f) ((state_smooth hp).contDiffAt.comp _ hf)
    ((((state_smooth hp).differentiable (by norm_num)) _).hasFDerivAt.comp _ hd)
    ((state_immersion hp _).comp hh) (by rw [Function.comp_apply,hf₀]; exact (hi hb).1) ?_ ht ?_
  · filter_upwards [hm] with a ha
    exact ⟨_,(minimizes_iff hp _).mp ha,rfl⟩
  filter_upwards [((steadyInput_cont hp) b hb).tendsto.eventually he,
    self_mem_nhdsWithin] with y hy hy'
  exact (congrArg (state hp) (hy (hi hy').2)).trans (hi hy').1

end HeatRigidity
