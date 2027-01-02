module

public import RigidityProof.StaticGrowth
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
## Finite kernel and invertibility after adding the kernel projection
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A C : E →L[ℝ] E}

omit [CompleteSpace E] in
theorem gradient_symmetric {F : E → ℝ} {G : E → E} {x : E}
    (hf : ∀ y, HasFDerivAt F (innerSL ℝ (G y)) y) (hg : HasFDerivAt G A x) (v w : E) :
    ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ := by
  rw [real_inner_comm (A w)]
  exact second_derivative_symmetric_of_eventually_of_real (Eventually.of_forall hf)
    ((innerSL ℝ).hasFDerivAt.comp x hg) v w

theorem compact_kernel (hc : IsCompactOperator C) (ha : A = 1+C) :
    FiniteDimensional ℝ (A.ker) := by
  have he : A.ker = Module.End.eigenspace (C : E →ₗ[ℝ] E) (-1) := by
    ext x
    change A x = 0 ↔ _
    rw [Module.End.mem_eigenspace_iff,neg_one_smul,ha]
    change x + C x = 0 ↔ C x = -x
    rw [add_comm,← eq_neg_iff_add_eq_zero]
  rw [he]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hc (-1) (by norm_num)

omit [CompleteSpace E] in
theorem compact_projection (N : Submodule ℝ E) [FiniteDimensional ℝ N] :
    IsCompactOperator N.starProjection := by
  have hi : IsCompactOperator (@id N) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact (hi.comp_clm N.orthogonalProjectionOnto).clm_comp N.subtypeL

omit [CompleteSpace E] in
theorem augmented_injective (N : Submodule ℝ E) [N.HasOrthogonalProjection]
    (hn : N = A.ker) (hs : ∀ v w, ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ)
    (x : E) (hx : (A + N.starProjection) x = 0) : x = 0 := by
  have hm : A (N.starProjection x) = 0 :=
    (show N.starProjection x ∈ A.ker from hn ▸ N.starProjection_apply_mem x)
  rw [add_apply] at hx
  have hh := congrArg (fun u => ⟪u,N.starProjection x⟫_ℝ) hx
  rw [inner_add_left,hs,hm,inner_zero_right,inner_zero_left,zero_add,inner_self_eq_zero] at hh
  rw [hh,add_zero] at hx
  have he : x ∈ N := by rw [hn]; exact hx
  exact (Submodule.starProjection_eq_self_iff.mpr he).symm.trans hh

theorem augmented_unit (N : Submodule ℝ E) [FiniteDimensional ℝ N]
    (hc : IsCompactOperator C) (ha : A = 1+C)
    (hn : N = A.ker) (hs : ∀ v w, ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ) :
    IsUnit (A + N.starProjection) := by
  have hi : IsCompactOperator ⇑(C+N.starProjection) := hc.add (compact_projection N)
  have hh : IsUnit (1+(C+N.starProjection)*1) := Switch.Spectral.invert hi (fun x hx => by
    apply augmented_injective N hn hs x
    rw [one_apply_eq_self,zero_sub,map_neg] at hx
    rw [ha,add_assoc,add_apply,one_apply_eq_self,← eq_neg_iff_add_eq_zero]
    exact hx)
  rwa [ha,add_assoc,← mul_one (C+N.starProjection)]

namespace Elliptic

def kernel (hp : Model P) (u : U g) := (hessian hp u).ker

instance (hp : Model P) (u : U g) : FiniteDimensional ℝ (kernel hp u) :=
  compact_kernel (compact_feedback hp u) rfl

theorem regular (hp : Model P) (u : U g) :
    IsUnit (hessian hp u + (kernel hp u).starProjection) :=
  augmented_unit _ (compact_feedback hp u) rfl rfl (gradient_symmetric (objective_deriv hp)
    (grad_deriv hp u))

end Elliptic

end HeatRigidity
