module

public import RigidityProof.FreeKernel

/-!
## Gaussian normalization and recovery on the interior of the ball
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Gaussian
variable {s t T ε : ℝ} {z : Space g} {f : Space g → ℝ}

theorem K_symm (x z : Space g) (t : ℝ) : K z t x = K x t z := by
  rw [K_apply,K_apply,norm_sub_rev]

theorem K_le (z x : Space g) (ht : 0 < t) : K z t x ≤ factor g t := by
  rw [K_apply]
  apply mul_le_of_le_one_right (factor_pos g ht).le
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (sq_nonneg _))

theorem normalized (z : Space g) (ht : 0 < t) : (∫ x, K z t x) = 1 := by
  simp_rw [K_apply]
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun x : Space g => Real.exp (-((4*t)⁻¹)*‖x‖^2)) z,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin,div_inv_eq_mul,
    show Real.pi*(4*t) = 4*Real.pi*t by ring,factor,neg_div,
    Real.rpow_neg (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem kernel_mass (z : Space g) (ht : 0 < t) :
    (∫ x, K z t x ∂dx g) ≤ 1 := by
  have h := normalized z ht
  exact (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => (K_pos z ht x).le)
    (integrable_of_integral_eq_one h)).trans_eq h

theorem rescale (z x : Space g) (hs : 0 < s) :
    s^g.n * K z (s^2) (z + s • x) = K (0:Space g) 1 x := by
  have h : ((s^2)^(-(g.n:ℝ)/2) : ℝ) = (s^g.n)⁻¹ := by
    rw [← Real.rpow_natCast_mul hs.le,show ((2:ℕ):ℝ)*(-(g.n:ℝ)/2) = -(g.n:ℝ) by
      push_cast;ring,Real.rpow_neg hs.le,Real.rpow_natCast]
  rw [K_apply,K_apply,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,sub_zero,
    show -((4*s^2)⁻¹)*(s*‖x‖)^2 = -((4*(1:ℝ))⁻¹)*‖x‖^2 by field_simp,
    factor,factor,Real.mul_rpow (by positivity) (by positivity),h,mul_one]
  field_simp

theorem transfer (z : Space g) (hs : 0 < s) (f : Space g → ℝ) :
    (∫ x, K z (s^2) x * f x ∂dx g) =
      ∫ v, K (0:Space g) 1 v * (domain g).indicator f (z+s • v) := by
  let F (x : Space g) := K z (s^2) x * (domain g).indicator f x
  have he : (∫ x, K z (s^2) x * f x ∂dx g) = ∫ x, F x := by
    rw [dx,← integral_indicator (domain_open g).measurableSet]
    simp only [F,indicator_mul_right]
  rw [he,← integral_add_left_eq_self F z]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space g))
    (fun x => F (z+x)) s (hR := hs.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul,← div_eq_inv_mul,
    eq_div_iff (by positivity),mul_comm] at h
  rw [← h,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [F]; rw [← mul_assoc,rescale z x hs])

theorem recover {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) (h0 : Tendsto σ atTop (𝓝 0))
    (hz : z ∈ domain g) (hf : Continuous f) :
    Tendsto (fun n => ∫ x, K z (σ n^2) x * f x ∂dx g) atTop (𝓝 (f z)) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space g) g.R).exists_bound_of_continuousOn
    hf.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC z (Metric.ball_subset_closedBall hz))
  have hm := (integrable_of_integral_eq_one (normalized (0:Space g) one_pos))
  have he : f z = ∫ v, K (0:Space g) 1 v * f z := by
    rw [integral_mul_const,normalized _ one_pos,one_mul]
  simp_rw [fun n => transfer z (hσ n) f]
  nth_rw 1 [he]
  refine tendsto_integral_of_dominated_convergence (fun v => K (0:Space g) 1 v * C)
    (fun n => (K_smooth (0:Space g) 1).continuous.aestronglyMeasurable.mul
      (((hf.measurable.indicator (domain_open g).measurableSet).comp
        (show Measurable (fun v => z+σ n • v) by fun_prop)).aestronglyMeasurable))
    (hm.mul_const _) (fun n => ?_) ?_
  · filter_upwards with v
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (K_pos _ one_pos _)]
    apply mul_le_mul_of_nonneg_left _ (K_pos _ one_pos _).le
    simp only [indicator]
    split_ifs with h
    · exact hC _ (Metric.ball_subset_closedBall h)
    · simpa using hc
  filter_upwards with v
  have ht := (h0.smul_const v).const_add z
  rw [zero_smul,add_zero] at ht
  apply Tendsto.const_mul
  apply ((hf.tendsto z).comp ht).congr'
  filter_upwards [ht.eventually ((domain_open g).mem_nhds hz)] with n hn
  exact (indicator_of_mem hn f).symm

end Gaussian

end HeatRigidity
