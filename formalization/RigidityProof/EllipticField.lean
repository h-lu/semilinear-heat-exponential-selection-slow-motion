module

public import RigidityProof.SuperDiff
public import RigidityProof.SharpEnergy

/-!
## The nonlinear Dirichlet map on the source Hilbert space
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Elliptic
variable {x y : H g}

def field (hp : Model P) (x : H g) := x + super hp.geometry P.f x (ones g)
def potential (hp : Model P) := super hp.geometry (deriv P.f)
def slopeMap (hp : Model P) (x : H g) : H g →L[ℝ] H g :=
  1 + potential hp x * poisson hp.geometry

theorem potential_spec (hp : Model P) (x : H g) :
    ActsAs (potential hp x) (fun ξ => deriv P.f (poisson hp.geometry x ξ)) :=
  super_spec hp.geometry (hp.smooth.continuous_deriv (by norm_num)) x

theorem potential_nonneg (hp : Model P) (x y : H g) :
    0 ≤ ⟪y,potential hp x y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [potential_spec hp x y] with ξ h
  rw [Pi.zero_apply,Real.inner_apply,h,← mul_assoc,mul_comm (y ξ),mul_assoc,← sq]
  exact mul_nonneg hp.mono.deriv_nonneg (sq_nonneg _)

theorem slope_unit (hp : Model P) (x : H g) : IsUnit (slopeMap hp x) := by
  have hh : IsCompactOperator ⇑(potential hp x * poisson hp.geometry) :=
    (poisson_compact hp.geometry).clm_comp (potential hp x)
  have hi : IsUnit (1 + potential hp x * poisson hp.geometry * 1) :=
    Switch.Spectral.invert hh (fun y he => by
      rw [one_apply_eq_self,zero_sub,map_neg] at he
      have he' := congrArg (fun z => ⟪poisson hp.geometry y,z⟫_ℝ) he
      change ⟪poisson hp.geometry y,y⟫_ℝ =
        ⟪poisson hp.geometry y,-potential hp x (poisson hp.geometry y)⟫_ℝ at he'
      rw [inner_neg_right] at he'
      have hd := (poisson_spec hp.geometry y).energy hp.geometry
      rw [inner_neg_right,neg_neg] at hd
      have h₀ : poisson hp.geometry y = 0 := by
        by_contra h
        linarith only [he',hd,potential_nonneg hp x (poisson hp.geometry y),
          mul_pos (gap_pos hp.geometry) (sq_pos_of_pos (norm_pos_iff.mpr h))]
      exact poisson_injective hp.geometry (h₀.trans (map_zero _).symm))
  simpa only [slopeMap,mul_one] using hi

theorem field_drift (hp : Model P) (x : H g) :
    Drift P (poisson hp.geometry x) (field hp x) := by
  refine ⟨_,super hp.geometry P.f x (ones g),poisson_spec hp.geometry x,?_,?_⟩
  · filter_upwards [super_spec hp.geometry hp.smooth.continuous x (ones g),ones_ae (g := g)]
      with ξ h h'
    rw [h,h',mul_one]
  unfold field
  abel

theorem field_injective (hp : Model P) : Function.Injective (field hp) := by
  intro x y h
  have hi := sharp_monotone hp (field_drift hp x) (field_drift hp y)
  rw [h,sub_self,inner_zero_right] at hi
  apply poisson_injective hp.geometry
  by_contra hh
  exact (mul_pos (firstRate_pos hp.geometry)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hh)))).not_ge hi

theorem field_smooth (hp : Model P) : ContDiff ℝ 2 (field hp) :=
  contDiff_id.add ((super_two hp.geometry (hp.smooth.of_le (by norm_num))).clm_apply contDiff_const)

theorem potential_smooth (hp : Model P) : ContDiff ℝ 2 (potential hp) :=
  super_two hp.geometry (hp.smooth.deriv' (n := 2))

theorem slope_smooth (hp : Model P) : ContDiff ℝ 2 (slopeMap hp) :=
  contDiff_const.add ((potential_smooth hp).mul contDiff_const)

theorem field_deriv (hp : Model P) (x : H g) :
    HasFDerivAt (field hp) (slopeMap hp x) x := by
  have hc := hp.smooth.continuous_deriv (by norm_num)
  have hh := (super_deriv hp.geometry (hp.smooth.of_le (by norm_num)) x).clm_apply
    (hasFDerivAt_const (ones g) x (𝕜 := ℝ))
  have he := (hasFDerivAt_id x (𝕜 := ℝ)).add hh
  convert he using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro h
  change h + potential hp x (poisson hp.geometry h) =
    h + (super hp.geometry P.f x 0 + secondSlot hp.geometry (potential hp x) h (ones g))
  rw [map_zero,zero_add]
  congr 1
  apply Lp.ext
  filter_upwards [secondSlot_spec hp.geometry hc x h (ones g),potential_spec hp x (poisson hp.geometry h),
    ones_ae (g := g)] with ξ h₁ h₂ h₃
  unfold potential at *
  rw [h₂,h₁,h₃,mul_one]

end Elliptic

end HeatRigidity
