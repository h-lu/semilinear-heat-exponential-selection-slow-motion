module

public import RigidityProof.EllipticState

/-!
## Smooth stationary adjoints and the compact term in the gradient
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Elliptic

def priceLoad (hp : Model P) (v : U g) :=
  Ring.inverse (slopeMap hp (load hp v)) (sourceField hp (state hp v))

def price (hp : Model P) (v : U g) := poisson hp.geometry (priceLoad hp v)

def feedback (hp : Model P) (v : U g) := cut (𝕜 := ℝ) (du_le_dx hp.geometry) (price hp v)

def grad (hp : Model P) (v : U g) := v + feedback hp v
def objective (hp : Model P) (v : U g) := running P (state hp v) v

theorem price_field (hp : Model P) (v : U g) :
    priceLoad hp v + potential hp (load hp v) (price hp v) = sourceField hp (state hp v) := by
  have h := Ring.mul_inverse_cancel _ (slope_unit hp (load hp v))
  have hi := congrArg (fun L : H g →L[ℝ] H g => L (sourceField hp (state hp v))) h
  exact hi

theorem adjoint (hp : Model P) (v : U g) : SteadyAdjoint P (state hp v) (price hp v) := by
  refine ⟨_,poisson_spec hp.geometry (priceLoad hp v),?_⟩
  have hh := price_field hp v
  filter_upwards [sourceField_ae hp (state hp v),potential_spec hp (load hp v) (price hp v),
    Lp.coeFn_neg (priceLoad hp v),Lp.coeFn_add (priceLoad hp v)
      (potential hp (load hp v) (price hp v))] with ξ h₁ h₂ h₃ h₄
  rw [hh,h₁,Pi.add_apply,h₂] at h₄
  rw [h₃,Pi.neg_apply,neg_neg,h₄]
  rfl

theorem priceLoad_smooth (hp : Model P) : ContDiff ℝ 2 (priceLoad hp) := by
  have hc : ContDiff ℝ 2 (fun v => sourceField hp (state hp v)) := by
    have hi := state_smooth hp
    unfold sourceField
    exact (contDiff_const (c := P.β)).smul ((liftObs g).contDiff.comp
      (((observe g).contDiff.comp hi).sub contDiff_const))
  unfold priceLoad
  refine ContDiff.clm_apply ?_ hc
  apply contDiff_iff_contDiffAt.mpr
  intro v
  have hi : ContDiffAt ℝ 2 Ring.inverse (slopeMap hp (load hp v)) := by
    obtain ⟨u,hu⟩ := slope_unit hp (load hp v)
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hi.comp v ((slope_smooth hp).comp (load_smooth hp)).contDiffAt

theorem price_smooth (hp : Model P) : ContDiff ℝ 2 (price hp) :=
  (poisson hp.geometry).contDiff.comp (priceLoad_smooth hp)

theorem feedback_smooth (hp : Model P) : ContDiff ℝ 2 (feedback hp) :=
  (cut (𝕜 := ℝ) (du_le_dx hp.geometry)).contDiff.comp (price_smooth hp)

theorem grad_smooth (hp : Model P) : ContDiff ℝ 2 (grad hp) :=
  contDiff_id.add (feedback_smooth hp)

def hessian (hp : Model P) (v : U g) : U g →L[ℝ] U g :=
  1 + fderiv ℝ (feedback hp) v

theorem grad_deriv (hp : Model P) (v : U g) : HasFDerivAt (grad hp) (hessian hp v) v :=
  (hasFDerivAt_id v).add (((feedback_smooth hp).differentiable (by norm_num)) v).hasFDerivAt

theorem compact_feedback (hp : Model P) (v : U g) :
    IsCompactOperator ⇑(fderiv ℝ (feedback hp) v) := by
  let C := cut (𝕜 := ℝ) (du_le_dx hp.geometry)
  let L := fderiv ℝ (priceLoad hp) v
  have hi := ((priceLoad_smooth hp).differentiable (by norm_num) v).hasFDerivAt
  have hh : HasFDerivAt (feedback hp) (C.comp ((poisson hp.geometry).comp L)) v :=
    C.hasFDerivAt.comp v ((poisson hp.geometry).hasFDerivAt.comp v hi)
  rw [hh.fderiv]
  exact ((poisson_compact hp.geometry).comp_clm L).clm_comp C

theorem objective_le (hp : Model P) (v : U g) : m P ≤ objective hp v := (steady hp v).m_le hp

theorem minimizes_iff (hp : Model P) (v : U g) :
    objective hp v = m P ↔ (state hp v,v) ∈ optima P :=
  ⟨fun h => (mem_optima_iff hp).mpr ⟨steady hp v,h⟩,fun h => ((mem_optima_iff hp).mp h).2⟩

theorem stationary (hp : Model P) {v : U g} (hv : objective hp v = m P) :
    grad hp v = 0 := by
  have hi := steady_stationary hp ((minimizes_iff hp v).mp hv) (adjoint hp v)
  exact eq_neg_iff_add_eq_zero.mp hi

end Elliptic

end HeatRigidity
