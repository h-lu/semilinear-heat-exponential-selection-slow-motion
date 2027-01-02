module

public import RigidityProof.PriceSlope
public import RigidityProof.NormEvolution

/-!
## Equation (9.2) for adjoints with the exact backward rate
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds

variable {s t : ℝ} {y p v h : Path g} {b : H g}

theorem backward_bound (hp : Model P) (hb : b ∈ wells P) (hst : s ≤ t)
    (hd : Derivatives s t p v h) (hc : ContinuousOn y (Icc s t))
    (hy : ∀ r ∈ Icc s t, BoundedBy (y r) (Yc P))
    (he : ∀ᵐ r ∂dt s t, ∀ᵐ ξ ∂dx g, -v r ξ - h r ξ + deriv P.f (y r ξ) * p r ξ =
      source P (y r) ξ) :
    ‖p s - steadyPrice P b‖ ≤ Real.exp (-(lam g*(t-s))) * ‖p t-steadyPrice P b‖ +
      D P * ∫ r, Real.exp (-(lam g*(r-s))) * ‖y r-b‖ ∂dt s t := by
  have ht := steadyTriple hp hb
  obtain ⟨l,hl,he'⟩ := ht.2.1
  have hn := (hd.sub (hl.frozen s t))
  rw [sub_zero] at hn
  have hi : Integrable (fun r => D P * ‖y r-b‖) (dt s t) :=
    ((hc.sub continuousOn_const).norm.integrableOn_Icc).const_mul _
  have hw := signed_evolution (σ := -1) (k := -lam g) hn.primitive hst hi
    (Eventually.of_forall fun _ => mul_nonneg (D_pos hp).le (norm_nonneg _)) (by
      filter_upwards [dt_ae_closed s t,he,hn.2.2.2] with r hr h₁ h₂
      have hx := sharp_adjoint hp (hy r hr) (well_Yc hp hb)
        ((triple_adjoint_bound hp ht).mono (Pm_le hp)) h₁ he' h₂
      rw [inner_neg_right] at hx
      simp only [Pi.sub_apply]
      linarith only [hx])
  simp only [Pi.sub_apply] at hw
  have hh := mul_le_mul_of_nonneg_left hw (Real.exp_pos (lam g*s)).le
  rw [mul_sub,← integral_const_mul] at hh
  have eq (r : ℝ) : Real.exp (lam g*s) * Real.exp (-lam g*r) =
      Real.exp (-(lam g*(r-s))) := by rw [← Real.exp_add]; congr 1; ring
  rw [show Real.exp (lam g*s) * (-1 * Real.exp (-lam g*s) * ‖p s - steadyPrice P b‖) =
    -‖p s - steadyPrice P b‖ by
      rw [neg_mul (lam g),Real.exp_neg]; field_simp,
    show Real.exp (lam g*s) * (-1 * Real.exp (-lam g*t) * ‖p t - steadyPrice P b‖) =
      -(Real.exp (-(lam g*(t-s)))*‖p t-steadyPrice P b‖) by rw [← eq]; ring] at hh
  rw [← integral_const_mul]
  rw [neg_sub_neg] at hh
  refine (sub_le_iff_le_add'.mp hh).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  rw [← eq]; ring

theorem Bounds.well_norms (hp : Model P) (hb : b ∈ wells P) :
    ‖steadyPrice P b‖ ≤ Pm P ∧ ‖steadyInput P b‖ ≤ Pm P := by
  have hi : _ ≤ Pm P := triple_adjoint_le hp (steadyTriple hp hb)
  constructor <;> linarith only [hi,supSize_nonneg (steadyPrice P b),
    norm_nonneg (steadyPrice P b),norm_nonneg (steadyInput P b)]

end HeatRigidity
