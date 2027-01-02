module

public import RigidityProof.TrialEnergy

/-!
## A uniform estimate for the two components of the control gradient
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

def costFactor (g : Geometry) (K : ℝ) := 1+2*((1+K)/gap g^2)

theorem factor_ge_one (g : Geometry) (hK : 0 ≤ K) : 1 ≤ costFactor g K :=
  le_add_of_nonneg_right (by positivity)

theorem pair_remainder (hp : Model P) (hJ : ‖J.M‖ ≤ K)
    (hx : Harmonic J ν (inject hp.geometry u+f) (inject hp.geometry v+j) x y)
    (hz : Harmonic J ν (inject hp.geometry (trial hp.geometry δ u p))
      (inject hp.geometry (trial hp.geometry δ v q)) z w) (h k : H g) :
    remainder J x z h + remainder J y w k ≤
      costFactor g K * (pairSq f h + pairSq j k) +
      (costFactor g K-1)*δ^2*(‖mismatch hp.geometry u p‖^2+‖mismatch hp.geometry v q‖^2) := by
  have hg := gap_pos hp.geometry
  have hK := (norm_nonneg _).trans hJ
  have hu := ((hx.sub hz).gain hp).trans (add_le_add
    (residual_le hp.geometry δ u p f) (residual_le hp.geometry δ v q j))
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ (1+K)/gap g^2 by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hv
  have hh : 0 ≤ (1+K)/gap g^2 := by positivity
  unfold costFactor pairSq
  linarith only [hv,remainder_le hJ x z h,remainder_le hJ y w k,
    mul_nonneg hh (sq_nonneg ‖f‖), mul_nonneg hh (sq_nonneg ‖j‖),
    mul_nonneg hh (sq_nonneg ‖h‖),mul_nonneg hh (sq_nonneg ‖k‖),
    sq_nonneg ‖f‖,sq_nonneg ‖j‖]

theorem mode_defect {a : U g} (hp : Model P) (hm : rho P = m P)
    (ht : Triple P b a r) (hJ : ‖J.M‖ ≤ K)
    (hx : Harmonic J ν (inject hp.geometry u+f) (inject hp.geometry v+j) x y)
    (hp' : Harmonic J (-ν) (h+J.M x) (k+J.M y) p q) :
    ‖mismatch hp.geometry u p‖^2+‖mismatch hp.geometry v q‖^2 ≤
      costFactor g K * (work hp.geometry u x p f h + work hp.geometry v y q j k +
        costFactor g K * (pairSq f h + pairSq j k)) := by
  let C := costFactor g K
  have hc : 0 < C := zero_lt_one.trans_le (factor_ge_one _ ((norm_nonneg _).trans hJ))
  obtain ⟨z,w,hz⟩ := J.harmonic_solve hp (well_bound hp (triple_well ht)) ν
    (inject hp.geometry (trial hp.geometry C⁻¹ u p))
    (inject hp.geometry (trial hp.geometry C⁻¹ v q))
  have hi := (trial_pair hp hm ht hx hp' hz).trans
    (add_le_add_right (pair_remainder hp hJ hx hz h k) _)
  have he : 2*C⁻¹-(C⁻¹)^2-(C-1)*(C⁻¹)^2 = C⁻¹ := by field_simp; ring
  rw [← inv_mul_le_iff₀ hc,← he,sub_mul]
  unfold C at *
  linarith only [hi]

end Variation

end HeatRigidity
