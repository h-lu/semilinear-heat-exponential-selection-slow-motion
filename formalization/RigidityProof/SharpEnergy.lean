module

public import RigidityProof.FirstRate

/-!
## Sharp contraction and energy inequalities

The comparison argument of HeatProof.Drift and HeatProof.Comparison is used
at the least eigenvalue, which replaces the older Poincaré lower bound.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T s t : ℝ} {x b F G : H g} {y z : Path g} {u w : Input g}

theorem sharp_monotone (hp : Model P) (hx : Drift P x F) (hb : Drift P b G) :
    firstRate g * ‖x-b‖ ^ 2 ≤ ⟪x-b,F-G⟫_ℝ := by
  obtain ⟨h,f,hh,hf,rfl⟩ := hx
  obtain ⟨k,e,hk,he,rfl⟩ := hb
  rw [sub_sub_sub_comm,inner_sub_right]
  linarith only [Reaction.monotone hp hf he,sharp_energy hp.geometry (hh.sub hk)]

theorem sharp_difference (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b w z)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ∃ v, Primitive s t (y-z) v ∧ ∀ᵐ r ∂dt s t,
      firstRate g * ‖(y-z) r‖ ^ 2 + ⟪(y-z) r,v r⟫_ℝ ≤ ‖(y-z) r‖ * ‖u r - w r‖ := by
  obtain ⟨v,hv,_,hd⟩ := (hy.balance hp.geometry hs hst ht).drift
  obtain ⟨v',hv',_,hd'⟩ := (hz.balance hp.geometry hs hst ht).drift
  refine ⟨v-v',hv.sub hv',?_⟩
  filter_upwards [hd,hd'] with r hr hr'
  have he := sharp_monotone hp hr hr'
  rw [sub_sub_sub_comm,inner_sub_right] at he
  apply le_trans (le_sub_iff_add_le.mp he)
  simp only [force,← map_sub,Pi.sub_apply]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
    rw [LinearIsometry.norm_map]))

theorem sharp_contract (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b u z)
    (ht : t ∈ Icc 0 T) :
    dist (y t) (z t) ≤ Real.exp (-(firstRate g*t)) * dist x b := by
  have hc : ContinuousOn (y-z) (Icc 0 t) :=
    (hy.2.2.1.sub hz.2.2.1).mono (Icc_subset_Icc le_rfl ht.2)
  have h := weighted_trace_bound (k := 2*firstRate g) hc ht.1 (integrable_const (0:ℝ))
  simp only [Pi.sub_apply,hy.2.2.2.1,hz.2.2.2.1,mul_zero,integral_zero,sub_nonpos] at h
  rw [dist_eq_norm,dist_eq_norm,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  apply (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,← two_mul,← mul_assoc]
  apply h
  intro s hs hst
  obtain ⟨v,hv,hd⟩ := sharp_difference hp hy hz hs hst ht.2
  refine ⟨v,hv,?_⟩
  filter_upwards [hd] with r hr
  simp only [Pi.sub_apply,sub_self,norm_zero,mul_zero] at hr
  linarith only [hr]

theorem sharp_dissipation (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b w z) :
    ‖y T-z T‖ ^ 2 + firstRate g * (∫ r, ‖y r-z r‖ ^ 2 ∂dt 0 T) ≤ ‖x-b‖ ^ 2 +
      (∫ r, ‖u r-w r‖ ^ 2 ∂dt 0 T) / firstRate g := by
  have hi := norm_sq_integrable (hy.2.1.sub hz.2.1)
  have hc : ContinuousOn (y-z) (Icc 0 T) := hy.2.2.1.sub hz.2.2.1
  have hj : Integrable (fun r => ‖(y-z) r‖ ^ 2) (dt 0 T) := (hc.norm.pow 2).integrableOn_Icc
  have h := weighted_trace_bound (k := 0) hc hy.1
    ((hi.div_const (firstRate g)).sub (hj.const_mul (firstRate g))) (by
      intro s hs hst
      obtain ⟨v,hv,hd⟩ := sharp_difference hp hy hz hs hst le_rfl
      refine ⟨v,hv,?_⟩
      filter_upwards [hd] with r hr
      rw [zero_mul,zero_add,Pi.sub_apply]
      exact le_sub_iff_add_le'.mpr (young_sq _ _ _ _ (firstRate_pos hp.geometry) hr))
  simp only [Pi.sub_apply,zero_mul,Real.exp_zero,one_mul,hy.2.2.2.1,hz.2.2.2.1] at h hi hj
  rw [integral_sub (hi.div_const (firstRate g)) (hj.const_mul (firstRate g)),
    integral_div,integral_const_mul] at h
  linarith only [h]

theorem sharp_replay_gap (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b u z) :
    (∫ r, ‖y r-z r‖ ^ 2 ∂dt 0 T) ≤ ‖x-b‖ ^ 2 / firstRate g := by
  have h := sharp_dissipation hp hy hz
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    integral_zero,zero_div,add_zero] at h
  exact (le_div_iff₀' (firstRate_pos hp.geometry)).mpr
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

end HeatRigidity
