module

public import RigidityProof.PhaseVertical

/-!
## Spatial tests inside the actuator for the rigidity identities
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton

variable {hg : Allowed g} {x y : H g} {φ : Space g → ℝ}

theorem inside_commute {L : Op g} {m : Space g → ℝ} (hg : Allowed g) (h : ActsAs L m)
    (x : H g) : Switch.inside hg (L x) = L (Switch.inside hg x) := by
  apply Lp.ext
  filter_upwards [inside_ae hg (L x),h (Switch.inside hg x),h x,inside_ae hg x] with ξ hi hj hk hl
  rw [hi,hj,hk,hl,mul_left_comm]

theorem inside_twice (hg : Allowed g) (x : H g) :
    Switch.inside hg (Switch.inside hg x) = Switch.inside hg x := by
  apply Lp.ext
  filter_upwards [inside_ae hg (Switch.inside hg x),inside_ae hg x] with ξ hi hj
  rw [hi,hj]
  by_cases h : ξ ∈ actuator g <;> simp [h]

theorem inside_test (hg : Allowed g) (h : Test (actuator g) φ) :
    Switch.inside hg (HeatSelection.field φ h.1.continuous) = HeatSelection.field φ h.1.continuous := by
  apply Lp.ext
  filter_upwards [inside_ae hg (HeatSelection.field φ h.1.continuous),HeatSelection.field_ae (hf := h.1.continuous)]
    with ξ hi he
  rw [hi,he]
  by_cases hm : ξ ∈ actuator g
  · simp [hm]
  rw [h.vanish hm,mul_zero]

theorem test_domain (hg : Allowed g) (h : Test (actuator g) φ) : Test (domain g) φ :=
  ⟨h.1,h.2.1,h.2.2.trans (Metric.ball_subset_ball hg.2.2.2.le)⟩

theorem test_trace (h : Test (domain g) φ) :
    ZeroTrace (HeatSelection.field φ h.1.continuous) (firstPair φ h.1).2 := by
  apply trace_iff.mpr
  exact (testPairs g).le_topologicalClosure ⟨φ,h,rfl⟩

theorem test_dirichlet (hg : Allowed g) (h : Test (actuator g) φ) :
    ∃ k : H g, Dirichlet (HeatSelection.field φ h.1.continuous) k ∧ Switch.inside hg k = k ∧
      ∃ R, BoundedBy (HeatSelection.field φ h.1.continuous) R := by
  let k := ∑ i, hessian h.1 i i
  have hd : Dirichlet (HeatSelection.field φ h.1.continuous) k :=
    ⟨_,hessian h.1,test_trace (test_domain hg h),fun i j => weakD_smooth (smooth_partial h.1 i) j,rfl⟩
  refine ⟨k,hd,?_,_,hd.bounded hg⟩
  unfold k
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => inside_test hg ((h.partial_isTest i).partial_isTest i)

theorem inside_zero (hg : Allowed g) (h : ∀ φ : Space g → ℝ, ∀ h : Test (actuator g) φ,
    ⟪HeatSelection.field φ h.1.continuous,x⟫_ℝ = 0) : Switch.inside hg x = 0 := by
  have hi : IntegrableOn (fun ξ => x ξ) (actuator g) volume :=
    ((Lp.memLp x).mono_measure (du_le_dx hg)).integrable (by norm_num)
  have he : ∀ᵐ ξ ∂du g, x ξ = 0 := by
    apply (ae_restrict_iff' (actuator_measurable g)).mpr
    apply (show IsOpen (actuator g) from Metric.isOpen_ball).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hi.locallyIntegrableOn
    intro φ hs hc ht
    have hφ : Test (actuator g) φ := ⟨hs,hc,ht⟩
    have hv := h φ hφ
    rw [field_inner] at hv
    change (∫ ξ in domain g, φ ξ • x ξ) = 0 at hv
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (by intro ξ hξ;rw [(test_domain hg hφ).vanish hξ,zero_smul])] at hv
    exact hv
  rw [← actuator_restrict hg,ae_restrict_iff' (actuator_measurable g)] at he
  apply Lp.ext
  filter_upwards [inside_ae hg x,he,Lp.coeFn_zero ℝ 2 (dx g)] with ξ hi he hz
  rw [hi,hz,Pi.zero_apply]
  by_cases hm : ξ ∈ actuator g
  · rw [he hm,mul_zero]
  rw [indicator_of_notMem hm,zero_mul]

end Hamilton

end HeatRigidity
