module

public import RigidityProof.SteadyGradient

/-!
## Differentiating the reduced cost and the state equation
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Elliptic

theorem load_variation (hp : Model P) (u v : U g) :
    slopeMap hp (load hp u) (fderiv ℝ (load hp) u v) = inject hp.geometry v := by
  have hd := (field_deriv hp (load hp u)).comp u
    ((load_smooth hp).differentiable (by norm_num) u).hasFDerivAt
  rw [show field hp ∘ load hp = inject hp.geometry by ext1; exact field_load hp _] at hd
  have hi := hd.unique (inject hp.geometry).toContinuousLinearMap.hasFDerivAt
  exact DFunLike.congr_fun hi v

theorem state_variation (hp : Model P) (u v : U g) :
    fderiv ℝ (state hp) u v = poisson hp.geometry (fderiv ℝ (load hp) u v) := by
  have hd := (poisson hp.geometry).hasFDerivAt.comp u
    ((load_smooth hp).differentiable (by norm_num) u).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv v

theorem state_immersion (hp : Model P) (u : U g) :
    Function.Injective (fderiv ℝ (state hp) u) := by
  intro v w he
  rw [state_variation,state_variation] at he
  apply (inject hp.geometry).injective
  rw [← load_variation hp u v,← load_variation hp u w,poisson_injective hp.geometry he]

theorem adjoint_variation (hp : Model P) (u v : U g) :
    ⟪sourceField hp (state hp u),fderiv ℝ (state hp) u v⟫_ℝ = ⟪feedback hp u,v⟫_ℝ := by
  rw [feedback,real_inner_comm v,← inject_inner hp.geometry,← load_variation hp u v,← price_field,
    state_variation]
  let q := fderiv ℝ (load hp) u v
  let Q := potential hp (load hp u)
  change ⟪priceLoad hp u + Q (price hp u),poisson hp.geometry q⟫_ℝ =
    ⟪q + Q (poisson hp.geometry q),price hp u⟫_ℝ
  rw [inner_add_left,inner_add_left,← poisson_symm,real_inner_comm _ q,
    (potential_spec hp (load hp u)).symm,real_inner_comm _ (Q _)]
  rfl

theorem objective_deriv (hp : Model P) (u : U g) :
    HasFDerivAt (objective hp) (innerSL ℝ (grad hp u)) u := by
  have hd := ((state_smooth hp).differentiable (by norm_num) u).hasFDerivAt
  have hz := ((observe g).hasFDerivAt.comp u hd).sub_const (target hp)
  have he := ((hasFDerivAt_id u (𝕜 := ℝ)).norm_sq.const_mul (1/2)).add
    (hz.norm_sq.const_mul (P.β/2))
  convert he using 1
  · ext v
    simp only [objective,hp.running_eq,Pi.add_apply,id_eq,Function.comp_apply]
    ring
  apply ContinuousLinearMap.ext
  intro v
  simp only [grad,innerSL_apply_apply,inner_add_left,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,id_eq,ContinuousLinearMap.id_apply,Function.comp_apply]
  rw [← adjoint_variation,sourceField,real_inner_smul_left,liftObs_inner]
  norm_num
  ring

end Elliptic

end HeatRigidity
