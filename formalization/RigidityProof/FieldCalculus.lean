module

public import RigidityProof.FirstRate

/-!
## Continuous families of spatial test functions as Hilbert-valued primitives
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {s t : ℝ} {F G : ℝ → Space g → ℝ}

def cylinder (g : Geometry) (s t : ℝ) := Icc s t ×ˢ Metric.closedBall (0 : Space g) g.R

theorem cylinder_compact (g : Geometry) (s t : ℝ) : IsCompact (cylinder g s t) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem field_time_cont (hf : ∀ r, Continuous (F r))
    (hc : ContinuousOn (Function.uncurry F) (cylinder g s t)) :
    ContinuousOn (fun r => field (F r) (hf r)) (Icc s t) := by
  apply Metric.continuousOn_iff.mpr
  intro b hb ε hε
  have h := (cylinder_compact g s t).uniformContinuousOn_of_continuous hc
  let d := ε / (1+‖ones g‖)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp h _ hd
  refine ⟨δ,hδ,fun a ha hab => ?_⟩
  rw [dist_eq_norm]
  have hl : BoundedBy (field (F a) (hf a) - field (F b) (hf b)) d := by
    filter_upwards [dx_ae g,field_ae (hf := hf a),field_ae (hf := hf b),
      Lp.coeFn_sub (field (F a) (hf a)) (field (F b) (hf b))] with x hx hj hk he
    have hx' := Metric.ball_subset_closedBall hx
    rw [he,Pi.sub_apply,hj,hk,← Real.dist_eq]
    exact (hh (a,x) ⟨ha,hx'⟩ (b,x) ⟨hb,hx'⟩ (by simpa [Prod.dist_eq] using hab)).le
  have he : d*(1+‖ones g‖) = ε := div_mul_cancel₀ _ (by positivity)
  exact hl.norm_le.trans_lt (by linarith only [hd,he])

theorem field_time_pair (hc : ContinuousOn (Function.uncurry G) (cylinder g s t))
    (v : H g) :
    Integrable (fun z : ℝ × Space g => G z.1 z.2 * v z.2) ((dt s t).prod (dx g)) := by
  obtain ⟨C,hC⟩ := (cylinder_compact g s t).exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (Function.uncurry G) ((dt s t).prod (dx g)) := by
    rw [dt,dx,Measure.prod_restrict]
    exact (hc.mono (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)).aestronglyMeasurable
      (measurableSet_Icc.prod (domain_open g).measurableSet)
  have hv := ((Lp.memLp v).integrable (by norm_num)).comp_snd (dt s t)
  apply (hv.norm.const_mul C).mono' (hm.mul hv.aestronglyMeasurable)
  have he : ∀ᵐ z ∂(dt s t).prod (dx g), z ∈ Icc s t ×ˢ domain g := by
    rw [dt,dx,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod (domain_open g).measurableSet)
  filter_upwards [he] with z hz
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z ⟨hz.1,Metric.ball_subset_closedBall hz.2⟩) (norm_nonneg _)

theorem field_primitive (hf : ∀ r, Continuous (F r)) (hg : ∀ r, Continuous (G r))
    (hc : ContinuousOn (Function.uncurry G) (cylinder g s t))
    (hd : ∀ x, ∀ r ∈ Icc s t, HasDerivAt (fun r => F r x) (G r x) r) :
    Primitive s t (fun r => field (F r) (hf r)) (fun r => field (G r) (hg r)) := by
  have hi : Integrable (fun r => field (G r) (hg r)) (dt s t) := (field_time_cont hg hc).integrableOn_Icc
  refine ⟨hi,?_⟩
  intro a ha
  rw [← sub_eq_iff_eq_add',← field_sub]
  apply ext_inner_right ℝ
  intro v
  conv_rhs => rw [real_inner_comm v,← integral_inner (hi.mono_measure (dt_mono le_rfl ha.2))]
  simp_rw [real_inner_comm _ v,field_inner,smul_eq_mul]
  have ht := hc.mono (show cylinder g s a ⊆ cylinder g s t from
    Set.prod_mono (Icc_subset_Icc le_rfl ha.2) Subset.rfl)
  rw [integral_integral_swap (field_time_pair ht v)]
  apply integral_congr_ae
  filter_upwards [dx_ae g] with x hx
  have h₁ : ContinuousOn (fun r => G r x) (Icc s a) := ht.comp
    (f := fun r => (r,x)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ hr => ⟨hr,Metric.ball_subset_closedBall hx⟩)
  have h₂ := Primitive.of_deriv ha.1
    (show ContinuousOn (fun r => F r x) (Icc s a) from fun r hr =>
      (hd x _ ⟨hr.1,hr.2.trans ha.2⟩).continuousAt.continuousWithinAt)
    h₁ (fun r hr => hd x _ ⟨hr.1.le,hr.2.le.trans ha.2⟩)
  rw [Pi.sub_apply,integral_mul_const]
  exact congrArg (· * v x) (sub_eq_iff_eq_add'.mpr (h₂.2 a (right_mem_Icc.mpr ha.1)))

end HeatRigidity
