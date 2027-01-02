module

public import RigidityProof.FlatMinimum

/-!
## Parametrizing the whole minimizing set by the kernel
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

theorem kernel_graph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {J : E → ℝ} {G : E → E} {x : E} {A : E →L[ℝ] E} {m K : ℝ}
    (N : Submodule ℝ E) [FiniteDimensional ℝ N]
    (hn : N = A.ker) (hu : IsUnit (A + N.starProjection))
    (hj : ∀ u, HasFDerivAt J (innerSL ℝ (G u)) u)
    (hm : J x = m) (hk : 0 < K) (hmin : ∀ v, J v = m → G v = 0)
    (hg : ∀ᶠ v in 𝓝 x, ∃ w, J w = m ∧ ‖v-w‖^2 ≤ K * (J v-m))
    (hc : ContDiff ℝ 2 G) (ha : HasFDerivAt G A x) :
    ∃ f : N → E, ContDiffAt ℝ 2 f 0 ∧ HasFDerivAt f N.subtypeL 0 ∧ f 0 = x ∧
      (∀ᶠ a in 𝓝 0, J (f a) = m) ∧
      ∀ᶠ v in 𝓝 x, J v = m → f (N.orthogonalProjectionOnto (v-x)) = v := by
  let F := fun v => G v + N.starProjection (v-x)
  have hF : ContDiff ℝ 2 F := hc.add (N.starProjection.contDiff.comp
    (contDiff_id.sub contDiff_const))
  have hd : HasFDerivAt F (A+N.starProjection) x := by
    simpa using! ha.add (N.starProjection.hasFDerivAt.comp x
      ((hasFDerivAt_id x (𝕜 := ℝ)).sub_const x))
  have h0 : F x = 0 := by simp [F,hmin x hm]
  obtain ⟨i,hi,hi₀,h₁,h₂⟩ := local_diffeo_unit hF.contDiffAt hd hu
  rw [h0] at hi hi₀ h₁
  let f := i ∘ N.subtypeL
  let q := N.orthogonalProjectionOnto ∘ F
  have hf : ContDiffAt ℝ 2 f 0 :=
    (show ContDiffAt ℝ 2 i (N.subtypeL 0) by rwa [map_zero]).comp 0 N.subtypeL.contDiff.contDiffAt
  have hf₀ : f 0 = x := by simp [f,hi₀]
  have ht : F ∘ f =ᶠ[𝓝 0] N.subtypeL :=
    (show Tendsto N.subtypeL (𝓝 0) (𝓝 0) by simpa using N.subtypeL.continuous.tendsto 0).eventually h₁
  have he (z : N) : A z = 0 := (show (z:E) ∈ A.ker from hn ▸ z.2)
  have hdf : HasFDerivAt f N.subtypeL 0 := by
    have hdf' := (hf.differentiableAt (by norm_num)).hasFDerivAt
    have hh := ((show HasFDerivAt F (A+N.starProjection) (f 0) by rw [hf₀]; exact hd).comp
      0 hdf').unique (N.subtypeL.hasFDerivAt.congr_of_eventuallyEq ht)
    have h : fderiv ℝ f 0 = N.subtypeL := by
      apply ContinuousLinearMap.ext
      intro z
      apply (ContinuousLinearEquiv.ofUnit hu.unit).injective
      change (A+N.starProjection) (fderiv ℝ f 0 z) = (A+N.starProjection) z
      rw [← ContinuousLinearMap.comp_apply,hh,add_apply,he,zero_add,
        Submodule.starProjection_eq_self_iff.mpr z.2]
      rfl
    rwa [h] at hdf'
  have eq : ∀ᶠ v in 𝓝 x, J v = m → f (N.orthogonalProjectionOnto (v-x)) = v := by
    filter_upwards [h₂] with v hv hv'
    simp only [F,hmin v hv',zero_add,Submodule.starProjection_apply] at hv
    exact hv
  refine ⟨f,hf,hdf,hf₀,?_,eq⟩
  have hz : HasFDerivAt (G ∘ f) (0 : N →L[ℝ] E) 0 := by
    have hi' := (show HasFDerivAt G A (f 0) by rwa [hf₀]).comp 0 hdf
    rwa [show A.comp N.subtypeL = 0 from ContinuousLinearMap.ext he] at hi'
  refine flat_graph hj hm hk hmin hg hf hf₀
    ((hc.contDiffAt.comp _ hf).hasStrictFDerivAt hz (by norm_num))
    (show ContDiffAt ℝ 2 q x from (N.orthogonalProjectionOnto.contDiff.comp hF).contDiffAt)
    (by simp [q,h0]) ?_ ?_
  · filter_upwards [ht] with a ha'
    exact (congrArg N.orthogonalProjectionOnto ha').trans
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self a)
  filter_upwards [eq] with v hv hv'
  simp only [q,Function.comp_apply,F,hmin v hv',zero_add,Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact hv hv'

end HeatRigidity
