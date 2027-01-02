module

public import RigidityProof.PositiveWave

/-!
## Testing the nonnegative form with a feedback variation
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {b r x y p q f j h k z w : H g} {u v : U g}
  {J : Linearized P b r} {hp : Model P} {hg : Allowed g} {ν δ K C : ℝ}

def remainder (J : Linearized P b r) (x z h : H g) :=
  ⟪x-z,J.M (x-z)⟫_ℝ + 2*⟪x-z,h⟫_ℝ

theorem trial_energy (hg : Allowed g) (J : Linearized P b r)
    (δ : ℝ) (u : U g) (p x z f h : H g) :
    ‖trial hg δ u p‖^2 + ⟪z,J.M z⟫_ℝ =
    work hg u x p f h + (δ^2-2*δ)*‖mismatch hg u p‖^2 + remainder J x z h +
      2*(⟪z,h+J.M x⟫_ℝ-⟪inject hg (trial hg δ u p),p⟫_ℝ) -
      (⟪x,h+J.M x⟫_ℝ-⟪inject hg u+f,p⟫_ℝ) := by
  have hs := J.weight.symm z x
  rw [real_inner_comm x] at hs
  simp only [work,remainder,map_sub,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right]
  linarith only [trial_sq hg δ u p,hs]

theorem trial_pair {a : U g} (hp : Model P) (hm : rho P = m P)
    (ht : Triple P b a r)
    (hx : Harmonic J ν (inject hp.geometry u+f) (inject hp.geometry v+j) x y)
    (hp' : Harmonic J (-ν) (h+J.M x) (k+J.M y) p q)
    (hz : Harmonic J ν (inject hp.geometry (trial hp.geometry δ u p))
      (inject hp.geometry (trial hp.geometry δ v q)) z w) :
    (2*δ-δ^2)*(‖mismatch hp.geometry u p‖^2+‖mismatch hp.geometry v q‖^2) ≤
      work hp.geometry u x p f h + work hp.geometry v y q j k +
        (remainder J x z h + remainder J y w k) := by
  have he := positive hp hm ht hz
  rw [harmonicCost,add_add_add_comm,trial_energy hp.geometry J δ u p x z f h,
    trial_energy hp.geometry J δ v q y w j k] at he
  linarith only [he,hx.pair hp',hz.pair hp']

theorem remainder_le (hJ : ‖J.M‖ ≤ K) (x z h : H g) :
    remainder J x z h ≤ (1+K)*‖x-z‖^2 + ‖h‖^2 := by
  have he := (le_abs_self _).trans ((linear_weight_bound J.M (x-z)).trans
    (mul_le_mul_of_nonneg_right hJ (sq_nonneg _)))
  unfold remainder
  linarith only [he,real_inner_le_norm (x-z) h,sq_nonneg (‖x-z‖-‖h‖)]

theorem residual_le (hg : Allowed g) (δ : ℝ) (u : U g) (p f : H g) :
    ‖inject hg u + f - inject hg (trial hg δ u p)‖^2 ≤
      2*(‖f‖^2+δ^2*‖mismatch hg u p‖^2) := by
  rw [trial,map_sub,sub_eq_add_neg (inject hg u) (inject hg _),sub_add_eq_sub_sub,add_sub_cancel_left,sub_neg_eq_add]
  refine (add_norm_sq _ _).trans_eq ?_
  rw [LinearIsometry.norm_map,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

end Variation

end HeatRigidity
