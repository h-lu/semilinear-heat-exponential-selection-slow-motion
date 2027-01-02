module

public import RigidityProof.SteadySizes

/-!
## Uniform multiplication bounds over actual stationary triples (§6.1)
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

variable {b p : H g} {a : U g} {K : ℝ}

theorem triple_well (ht : Triple P b a p) : b ∈ wells P :=
  mem_wells_iff.mpr ⟨_,ht.1⟩

theorem triple_adjoint_le (hp : Model P) (ht : Triple P b a p) :
    supSize p + ‖p‖ + ‖a‖ ≤ sSup (adjointSizes P) :=
  (adjointSizes_max hp).2 ⟨b,a,p,ht,rfl⟩

theorem triple_adjoint_bound (hp : Model P) (ht : Triple P b a p) :
    BoundedBy p (sSup (adjointSizes P)) := by
  have hm := price_mem_top hp (triple_well ht)
  rw [steadyPrice_eq hp ht.2.1] at hm
  exact (supSize_bound hm).mono
    (((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans (triple_adjoint_le hp ht))

theorem uniform_weights (hp : Model P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b a p, Triple P b a p →
      (∀ᵐ ξ ∂dx g, |deriv P.f (b ξ)| ≤ K) ∧
      (∀ᵐ ξ ∂dx g, |multiplier P b p ξ| ≤ K) := by
  obtain ⟨k,Q,hQ⟩ := hp.coefficient (stateRadius P)
  have hc := (hp.smooth.deriv' (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := -stateRadius P) (b := stateRadius P)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max k (P.β + L * sSup (adjointSizes P)),Q.nonneg.trans (le_max_left _ _),?_⟩
  intro b a p ht
  have hb := well_bound hp (triple_well ht)
  constructor
  · filter_upwards [hb] with ξ h
    rw [← hQ _ h,abs_of_nonneg (Q.bounds _).1]
    exact (Q.bounds _).2.trans (le_max_left _ _)
  filter_upwards [hb,triple_adjoint_bound hp ht] with ξ h h'
  have hi : |(exterior g).indicator (fun _ => P.β) ξ| ≤ P.β := by
    by_cases hi : ξ ∈ exterior g <;> simp [hi,abs_of_pos hp.beta_pos,hp.beta_pos.le]
  have hd := hL _ (abs_le.mp h)
  refine (abs_sub _ _).trans ((add_le_add hi ?_).trans (le_max_right _ _))
  rw [abs_mul]
  exact mul_le_mul hd h' (abs_nonneg _) ((norm_nonneg _).trans hd)

theorem cx_multiplier_norm {Q : Op g} {f : Space g → ℝ} (hq : ActsAs Q f)
    (h : ∀ᵐ ξ ∂dx g, |f ξ| ≤ K) (x : HC g) : ‖cxMap Q x‖ ≤ K * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cx_acts hq x,h] with ξ he ht
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

theorem uniform_frame (hp : Model P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b a p, Triple P b a p → ∀ J : Linearized P b p, ∀ X,
      ‖cx (frame hp.geometry J) X‖ ≤ K * ‖X‖ := by
  obtain ⟨K,hK,h⟩ := uniform_weights hp
  refine ⟨1+2*K,by positivity,fun b a p ht J X => ?_⟩
  obtain ⟨hq,hm⟩ := h b a p ht
  have hi (x : HC g) : ‖cxMap (Switch.inside hp.geometry) x‖ ≤ 1 * ‖x‖ := by
    apply cx_multiplier_norm (inside_ae hp.geometry)
    filter_upwards with ξ
    by_cases h : ξ ∈ actuator g <;> simp [h]
  have hl : ‖X.1‖ ≤ ‖X‖ := le_max_left _ _
  have hr : ‖X.2‖ ≤ ‖X‖ := le_max_right _ _
  have hu := mul_le_mul_of_nonneg_left hl hK
  have hv := mul_le_mul_of_nonneg_left hr hK
  rw [frame,cx_blocks,Prod.norm_def]
  apply max_le
  · apply (norm_sub_le _ _).trans
    linarith only [hi X.2,cx_multiplier_norm J.potential hq X.1,hu,hr,
      mul_nonneg hK (norm_nonneg X)]
  apply (norm_add_le _ _).trans
  linarith only [cx_multiplier_norm J.weight hm X.1,cx_multiplier_norm J.potential hq X.2,
    hu,hv,norm_nonneg X]

end HeatRigidity
