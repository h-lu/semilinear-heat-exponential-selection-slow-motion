module

public import RigidityProof.ApproxIdentity

/-!
## Recovering essential pointwise inequalities from Gaussian pairings
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Gaussian
variable {B t C : ℝ} {x : H g} {f : Space g → ℝ}

theorem dual_integrable (ht : 0 < t) (hf : Continuous f) (x : H g) (_hC : 0 ≤ C)
    (hb : ∀ z ∈ domain g, ‖f z‖ ≤ C) :
    Integrable (Function.uncurry (fun z v => K v t z * f z * x v)) ((dx g).prod (dx g)) := by
  apply Integrable.bdd_mul (((Lp.memLp x).integrable (by norm_num)).comp_snd (dx g))
    (f := fun p : Space g × Space g => K p.2 t p.1 * f p.1) (c := factor g t * C)
  · apply Continuous.aestronglyMeasurable
    simp only [K_apply]
    fun_prop
  have hd : ∀ᵐ p ∂(dx g).prod (dx g), p ∈ domain g ×ˢ domain g := by
    rw [dx,Measure.prod_restrict]
    exact ae_restrict_mem ((domain_open g).measurableSet.prod (domain_open g).measurableSet)
  filter_upwards [hd] with p hp
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (K_pos _ ht _)]
  exact mul_le_mul (K_le _ _ ht) (hb p.1 hp.1) (norm_nonneg _) (factor_pos g ht).le

theorem dual_bound (ht : 0 < t) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hC : 0 ≤ C)
    (hb : ∀ z ∈ domain g, ‖f z‖ ≤ C)
    (hu : ∀ z, ⟪kernel z t,x⟫_ℝ ≤ B) :
    (∫ v, ∫ z, K v t z * f z * x v ∂dx g ∂dx g) ≤ B * ∫ z, f z ∂dx g := by
  have hi := dual_integrable ht hf x hC hb
  rw [← integral_integral_swap hi,← integral_const_mul]
  refine integral_mono hi.integral_prod_left ((continuous_integrable_dx hf).const_mul _) ?_
  intro z
  have he := mul_le_mul_of_nonneg_right (hu z) (hn z)
  rw [kernel,field_inner,← integral_mul_const] at he
  refine le_trans (le_of_eq (integral_congr_ae ?_)) he
  filter_upwards with v
  rw [K_symm,smul_eq_mul]
  ring

theorem upper_test (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hu : ∀ t : ℝ, 0 < t → ∀ z, ⟪kernel z t,x⟫_ℝ ≤ B) :
    ⟪field f hf,x⟫_ℝ ≤ B * ∫ z, f z ∂dx g := by
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:Space g) g.R).exists_bound_of_continuousOn
    hf.continuousOn
  let C := max c 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb : ∀ z ∈ domain g, ‖f z‖ ≤ C := fun z hz =>
    (hc z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
  let σ (n : ℕ) : ℝ := 1 / (n+1:ℝ)
  have hσ (n : ℕ) : 0 < σ n := by unfold σ; positivity
  have ht (n : ℕ) := pow_pos (hσ n) 2
  rw [field_inner]
  refine le_of_tendsto (x := (atTop : Filter ℕ)) ?_ (Eventually.of_forall fun n => dual_bound (ht n) hf hn hC hb
    (hu _ (ht n)))
  have hm := (Lp.memLp x).integrable (by norm_num)
  refine tendsto_integral_of_dominated_convergence (fun v => C * ‖x v‖)
    (fun n => (dual_integrable (ht n) hf x hC hb).integral_prod_right.aestronglyMeasurable)
    (hm.norm.const_mul _) (fun n => ?_) ?_
  · filter_upwards with v
    rw [integral_mul_const,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (norm_integral_le_of_norm_le ((continuous_integrable_dx
      (K_smooth v (σ n^2)).continuous).mul_const C) ?_)
    · rw [integral_mul_const]
      exact mul_le_of_le_one_left hC (kernel_mass v (ht n))
    filter_upwards [dx_ae g] with z hz
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (K_pos _ (ht n) _)]
    exact mul_le_mul_of_nonneg_left (hb z hz) (K_pos _ (ht n) _).le
  filter_upwards [dx_ae g] with v hv
  simp_rw [integral_mul_const,smul_eq_mul]
  exact (recover hσ tendsto_one_div_add_atTop_nhds_zero_nat hv hf).mul_const _

theorem recover_upper (hB : 0 ≤ B) (hu : ∀ t : ℝ, 0 < t → ∀ z, ⟪kernel z t,x⟫_ℝ ≤ B) :
    ∀ᵐ ξ ∂dx g, x ξ ≤ B := by
  have hs : IsClosed {y : H g | ⟪magnitude y,x⟫_ℝ ≤ B * mass y} :=
    isClosed_le (magnitude_continuous.inner continuous_const) (continuous_const.mul mass_continuous)
  have he (y : H g) : ⟪magnitude y,x⟫_ℝ ≤ B * mass y := by
    refine (show y ∈ {v : H g | ⟪magnitude v,x⟫_ℝ ≤ B * mass v} from
      closure_minimal ?_ hs (polys.dense g y))
    rintro _ ⟨f,d,hf,rfl⟩
    have h := (polys.smooth hf).continuous
    have hm : magnitude (field f h) = field (fun z => |f z|) h.abs := by
      apply Lp.ext
      filter_upwards [magnitude_ae (field f h),field_ae (hf := h),
        field_ae (hf := h.abs)] with z h₁ h₂ h₃
      rw [h₁,h₂,h₃]
    change ⟪magnitude (field f h),x⟫_ℝ ≤ B * mass (field f h)
    rw [hm,mass_field]
    exact upper_test h.abs (fun _ => abs_nonneg _) hu
  apply upper_of_pairing hB
  intro y hy
  have hh : magnitude y = y := by
    apply Lp.ext
    filter_upwards [magnitude_ae y,hy] with z hz hz' using hz.trans (abs_of_nonneg hz')
  simpa only [hh,real_inner_comm x] using he y

end Gaussian

end HeatRigidity
