module

public import RigidityProof.PrefixCost

/-!
## Uniform cost bounds and the state maximum on a bounded interval
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton

namespace Coercive

variable {W : H g → ℝ} {A B C D S R L T M a d K s t δ μ ε τ η : ℝ}
  {x b c : H g} {hp : Model P} {X Y : ℝ → E g}
  {G y z p q : Path g} {u v : Input g}

theorem arc_cost (hp : Model P) (S T : ℝ) :
    ∃ C : ℝ, ∀ {x : H g} {u : Input g} {y : Path g}, BoundedArc P S T x u y → cost P T u y ≤ C := by
  let M := S^2/2+P.β/2*(S*‖ones g‖+‖target hp‖)^2
  refine ⟨T*M,?_⟩
  intro x u y h
  rw [show T*M = ∫ _ : ℝ, M ∂dt 0 T by rw [integral_const,dt_univ h.heat.1,sub_zero,smul_eq_mul]]
  apply integral_mono_ae (h.heat.running_integrable hp) (integrable_const _)
  filter_upwards [h.controls,dt_ae_closed 0 T] with t ht hs
  rw [hp.running_eq]
  have hi := (norm_sub_le (observe g (y t)) (target hp)).trans
    (add_le_add_left ((observe_le _).trans (h.states _ hs).norm_le) _)
  exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 2) zero_le_two)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) (half_pos hp.beta_pos).le)

theorem arc_charges (hp : Model P) (S L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : H g} {u : Input g} {y : Path g}, BoundedArc P S L x u y →
      Metric.infDist (y L) (wells P)^2 + dissipation P y u 0 L ≤ C := by
  obtain ⟨⟨b,v⟩,hb⟩ := hp.optima_nonempty
  let M := S*‖ones g‖+‖b‖
  let N := M^2+(S+‖v‖)^2
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨M^2+|L| * N+1,by positivity,?_⟩
  intro x u y h
  have hi (t) (ht : t ∈ Icc 0 L) : ‖y t-b‖ ≤ M :=
    (norm_sub_le ..).trans (add_le_add_left (h.states _ ht).norm_le _)
  have he := Metric.infDist_le_dist_of_mem (x := y L) (mem_wells_iff.mpr ⟨v,hb⟩)
  rw [dist_eq_norm] at he
  refine le_trans (add_le_add (pow_le_pow_left₀ Metric.infDist_nonneg
    (he.trans (hi _ (right_mem_Icc.mpr h.heat.1))) 2) ?_) (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self L) hN)
  rw [show L*N = ∫ _ : ℝ, N ∂dt 0 L by rw [integral_const,dt_univ h.heat.1,sub_zero,smul_eq_mul]]
  apply integral_mono_ae (dissipation_integrable hp h.heat) (integrable_const _)
  filter_upwards [h.controls,dt_ae_closed 0 L] with t ht ht'
  exact (pairDistSq_le hb _ _).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hi t ht') 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add_left ht _)) 2))

theorem BoundedArc.maximum (h : BoundedArc P S L x u y) (b : H g) :
    ∃ a : ℝ, 0 ≤ a ∧ ‖x-b‖ ≤ a ∧ (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ a) ∧
      ∀ d : ℝ, (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ d) → a ≤ d := by
  obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.heat.1)
    (h.heat.2.2.1.sub continuousOn_const (g := fun _ => b)).norm
  refine ⟨_,norm_nonneg (y s-b),?_,fun t ht => he ht,fun d hd => hd _ hs⟩
  rw [← h.heat.2.2.2.1]
  exact he (left_mem_Icc.mpr h.heat.1)

end Coercive

end HeatRigidity
