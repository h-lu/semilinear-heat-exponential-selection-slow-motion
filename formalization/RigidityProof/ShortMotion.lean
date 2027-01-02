module

public import RigidityProof.BackwardSlope

/-!
## Local motion controlled by dissipation on the joint graph, Section 9.1
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {s t T : ℝ} {x b : H g} {y : Path g} {u : Input g}

theorem input_graph (hp : Model P) (hb : b ∈ wells P) (x : H g) (a : U g) :
    ‖a-steadyInput P b‖ ≤ (1+d₀ P)*Real.sqrt (pairDistSq P x a) + d₀ P * ‖x-b‖ := by
  let f := fun w : H g × U g => ‖x-w.1‖^2 + ‖a-w.2‖^2
  obtain ⟨⟨c,v⟩,hv,he⟩ := hp.optima_compact.exists_isMinOn hp.optima_nonempty
    (show ContinuousOn f (optima P) by unfold f; fun_prop)
  have hi : ‖x-c‖^2 + ‖a-v‖^2 ≤ pairDistSq P x a :=
    le_csInf (hp.optima_nonempty.image f) (by rintro _ ⟨w,hw,rfl⟩; exact he hw)
  have hv' := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hi)
  have hc := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hi)
  have hm := input_slope hp (mem_wells_iff.mpr ⟨v,hv⟩) hb
  rw [steadyInput_eq hp hv] at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub c x b)
    (d₀_pos hp).le)
  rw [norm_sub_rev c x] at hh
  linarith only [hh,norm_sub_le_norm_sub_add_norm_sub a v (steadyInput P b),hv',
    mul_le_mul_of_nonneg_left hc (d₀_pos hp).le]

def defect (P : Problem g) (y : Path g) (u : Input g) (r : ℝ) :=
  Real.sqrt (pairDistSq P (y r) (u r))

theorem defect_sq (P : Problem g) (y : Path g) (u : Input g) (r : ℝ) :
    defect P y u r ^ 2 = pairDistSq P (y r) (u r) := Real.sq_sqrt (pairDistSq_nonneg ..)

theorem defect_lp (hp : Model P) (hy : Heat P T x u y) :
    MemLp (defect P y u) 2 (dt 0 T) := by
  have hi := dissipation_integrable hp hy
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
    hi.aestronglyMeasurable)).mpr
  change Integrable (fun r => defect P y u r ^ 2) _
  simpa only [defect_sq] using! (show Integrable (fun r => pairDistSq P (y r) (u r)) _ from hi)

theorem defect_sum (hp : Model P) (hy : Heat P T x u y) :
    (∫ r, defect P y u r ∂dt 0 T) ≤ Real.sqrt (T*dissipation P y u 0 T) := by
  have hi := integral_sq_le (defect_lp hp hy)
  simp only [dt_univ hy.1,sub_zero,Real.norm_eq_abs,sq_abs,defect_sq] at hi
  exact Real.le_sqrt_of_sq_le hi

theorem short_growth (hp : Model P) (hy : Heat P T x u y) (hb : b ∈ wells P) :
    Real.exp (-d₀ P*T) * ‖y T-b‖ - ‖x-b‖ ≤
      (1+d₀ P) * Real.sqrt (T*dissipation P y u 0 T) := by
  let B := fun r => (1+d₀ P)*defect P y u r
  have hd := d₀_pos hp
  have hi : Integrable B (dt 0 T) :=
    ((defect_lp hp hy).integrable (by norm_num)).const_mul _
  have hn (r : ℝ) : 0 ≤ B r := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hw := weighted_integrable (-d₀ P) hi
  have hc : ContinuousOn (fun r => Real.exp (-d₀ P*r) * ‖y r-b‖) (Icc 0 T) :=
    (by fun_prop : ContinuousOn (fun r => Real.exp (-d₀ P*r)) (Icc 0 T)).mul
      (hy.2.2.1.sub continuousOn_const).norm
  have hh := closed_trace_bound hc hw hy.1 (by
    intro s hs hst
    obtain ⟨v,hv,h⟩ := sharp_difference hp hy
      ((steadyInput_mem hb).1.heat hp.geometry hy.1) hs hst le_rfl
    apply norm_evolution hv hst.le (hi.mono_measure (dt_mono hs.le le_rfl))
      (Eventually.of_forall hn)
    filter_upwards [h] with r hr
    have he : ‖u r - steadyInput P b‖ ≤ B r + d₀ P * ‖y r-b‖ := input_graph hp hb _ _
    simp only [Pi.sub_apply] at hr ⊢
    linarith only [hr,mul_le_mul_of_nonneg_left he (norm_nonneg (y r-b)),
      mul_nonneg (firstRate_pos hp.geometry).le (sq_nonneg (‖y r-b‖))])
  rw [mul_zero,Real.exp_zero,one_mul,hy.2.2.2.1] at hh
  refine hh.trans ((integral_mono_ae hw hi ?_).trans ?_)
  · filter_upwards [dt_ae_closed 0 T] with r hr
    exact mul_le_of_le_one_left (hn _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.1))
  · unfold B
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (defect_sum hp hy) (by positivity)

theorem short_motion (hp : Model P) (hy : Heat P T x u y) (hb : b ∈ wells P)
    (hT : T ≤ 2) :
    ‖y T-b‖ ≤ Cs P * (‖x-b‖ + Real.sqrt (dissipation P y u 0 T)) := by
  have hd := d₀_pos hp
  have hh := short_growth hp hy hb
  rw [neg_mul,Real.exp_neg,sub_le_iff_le_add',inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  have h₁ := Real.exp_le_exp.mpr (show d₀ P*T ≤ 2*d₀ P by nlinarith only [hd,hT])
  have h₂ : Real.sqrt (T*dissipation P y u 0 T) ≤ 2 * Real.sqrt (dissipation P y u 0 T) := by
    have h₀ := dissipation_nonneg P y u 0 T
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt h₀]
    exact mul_le_mul_of_nonneg_right (by linarith only [hT]) h₀
  rw [Cs,mul_comm _ (Real.exp _),mul_assoc]
  refine hh.trans (mul_le_mul h₁ ?_ (by positivity) (Real.exp_pos _).le)
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+d₀ P by positivity),
    norm_nonneg (x-b),mul_nonneg hd.le (norm_nonneg (x-b))]

end HeatRigidity
