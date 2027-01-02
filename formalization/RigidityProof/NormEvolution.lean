module

public import RigidityProof.SharpEnergy

/-!
## Weighted norm inequalities at either end of an interval
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {s t k σ : ℝ} {y v : ℝ → E} {b : ℝ → ℝ}

theorem signed_rate (hy : Primitive s t y v) (hst : s ≤ t)
    (hb : ∀ᵐ r ∂dt s t, 0 ≤ b r)
    (he : ∀ᵐ r ∂dt s t, σ * (k * ‖y r‖ ^ 2 + ⟪y r, v r⟫_ℝ) ≤ ‖y r‖ * b r) :
    ∀ᵐ r ∂dt s t, σ * (k * ‖y r‖ + deriv (fun x => ‖y x‖) r) ≤ b r := by
  have ha : AbsolutelyContinuousOnInterval (fun x => ‖y x‖) s t :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hy.ac hst)
  filter_upwards [hy.hasDeriv hst,dt_ae_closed s t,ae_restrict_of_ae ha.ae_differentiableAt,
    hb,he] with r hr hr' h h₀ h₁
  rcases (norm_nonneg (y r)).eq_or_lt with hz|hz
  · have hm : IsLocalMin (fun x => ‖y x‖) r :=
      Eventually.of_forall fun x => hz.symm.le.trans (norm_nonneg _)
    rw [hm.deriv_eq_zero,← hz,mul_zero,zero_add,mul_zero]
    exact h₀
  have hn := (h (Icc_subset_uIcc hr')).hasDerivAt
  have hh := hr.norm_sq.unique (hn.pow 2)
  norm_num [Pi.pow_apply] at hh
  apply le_of_mul_le_mul_left _ hz
  linarith only [h₁,congrArg (σ * ·) hh]

theorem signed_evolution (hy : Primitive s t y v) (hst : s ≤ t)
    (hi : Integrable b (dt s t)) (hb : ∀ᵐ r ∂dt s t, 0 ≤ b r)
    (he : ∀ᵐ r ∂dt s t, σ * (k * ‖y r‖ ^ 2 + ⟪y r, v r⟫_ℝ) ≤ ‖y r‖ * b r) :
    σ * Real.exp (k*t) * ‖y t‖ - σ * Real.exp (k*s) * ‖y s‖ ≤
      ∫ r, Real.exp (k*r) * b r ∂dt s t := by
  let q := fun r => σ * Real.exp (k*r) * ‖y r‖
  have hc : ContDiff ℝ 1 (fun r => σ * Real.exp (k*r)) := by fun_prop
  have ha : AbsolutelyContinuousOnInterval (fun x => ‖y x‖) s t :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hy.ac hst)
  have hac : AbsolutelyContinuousOnInterval q s t :=
    hc.contDiffOn.absolutelyContinuousOnInterval.mul ha
  change q t - q s ≤ _
  rw [← hac.integral_deriv_eq_sub, ← dt_integral hst]
  apply integral_mono_ae ((dt_integrable_iff hst).mpr hac.intervalIntegrable_deriv)
    (weighted_integrable k hi)
  filter_upwards [signed_rate hy hst hb he,ae_restrict_of_ae ha.ae_differentiableAt,
    dt_ae_closed s t] with r hr h ht
  have hd : HasDerivAt (fun r => Real.exp (k*r)) (Real.exp (k*r)*k) r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul k).exp
  rw [show deriv q r = _ from ((hd.const_mul σ).mul (h (Icc_subset_uIcc ht)).hasDerivAt).deriv]
  linarith only [mul_le_mul_of_nonneg_left hr (Real.exp_pos (k*r)).le]

theorem norm_evolution (hy : Primitive s t y v) (hst : s ≤ t)
    (hi : Integrable b (dt s t)) (hb : ∀ᵐ r ∂dt s t, 0 ≤ b r)
    (he : ∀ᵐ r ∂dt s t, k * ‖y r‖ ^ 2 + ⟪y r, v r⟫_ℝ ≤ ‖y r‖ * b r) :
    Real.exp (k*t) * ‖y t‖ - Real.exp (k*s) * ‖y s‖ ≤
      ∫ r, Real.exp (k*r) * b r ∂dt s t := by
  simpa only [one_mul] using signed_evolution (σ := 1) (k := k) hy hst hi hb
    (by simpa only [one_mul] using he)

end HeatRigidity
