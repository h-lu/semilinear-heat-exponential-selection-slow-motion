module

public import RigidityProof.CoreLabels

/-!
## A positive lower bound for the signed cost on mismatches
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {T R a : ℝ} {x : H g} {y : Path g} {u : Input g} {φ : H g → ℝ}

theorem Core.crossing (l : Core P k R a T x u y) (hp : Model P) (hk : 8 ≤ k) :
    dist (y (coreLeft P k R a T)) (y (coreRight P k a T)) ≤
      (1+Cs P)*coreError P k a T + 4*Cs P*Real.sqrt (12*a) := by
  have hl := left_mem_Icc.mpr l.ends
  have hr := right_mem_Icc.mpr l.ends
  refine (l.osc hp hk hl hr l.ends).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) (mul_nonneg (by norm_num) (Cs_pos hp).le)))
  have he : (coreRight P k a T-coreLeft P k R a T)/T ≤ 1 :=
    (div_le_one l.time_pos).mpr ((sub_le_self _ (l.subset hl).1).trans (l.subset hr).2)
  have hi := (div_le_one l.time_pos).mpr l.time
  linarith only [mul_le_mul_of_nonneg_left he l.scale.le,mul_le_mul_of_nonneg_left hi l.scale.le]

theorem succeeds.no_small_core (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, ∀ u y, ¬ Core P k R a T x u y := by
  obtain ⟨δ,hδ,h⟩ := hs.separation hp hx hd
  have ht : Tendsto (fun a : ℝ => 4*Cs P*Real.sqrt (12*a)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => 4*Cs P*Real.sqrt (12*a)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨a,ha,he⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (ht.eventually_lt_const (half_pos hδ))).exists
  refine ⟨a,ha,?_⟩
  have hi := ((hs.loss_zero hp hx a).const_mul 2).add
    ((coreError_tendsto hp hs.1 a).const_mul (3+Cs P))
  rw [mul_zero,mul_zero,add_zero] at hi
  filter_upwards [hi.eventually_lt_const (half_pos hδ)] with T hT
  intro u y l
  obtain ⟨b,hb,c,hc,hl,hr,h₁,h₂⟩ := l.labels hp hs hx
  rw [dist_comm] at h₁
  have hh := dist_triangle4 b (y (coreLeft P k R a T)) (y (coreRight P k a T)) c
  linarith only [h b hb c hc,hl,hr,h₁,h₂,hh,l.crossing hp hs.1,he,hT]

theorem succeeds.slow_cost (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      c/T ≤ excessValue P x T - correction P k φ R x ∧
      excessValue P x T - correction P k φ R x ≤ K/T := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hm := comparison_mean hp hs.1 hs.2.2.1
  rw [correction_eq hp hm hw hs (hs.eq_value hp hw) hx]
  obtain ⟨a,ha,he⟩ := hs.no_small_core hp hx hd
  obtain ⟨K,hK,h⟩ := hs.upper hp hw (initial_nonneg hp.geometry hx)
  have hk := positive_index hs.1
  refine ⟨a/k,K,by positivity,hK,?_⟩
  filter_upwards [he,hs.core_if hp hw hx ha,eventually_ge_atTop (8:ℝ)] with T he' hi hT
  obtain ⟨u,y,ho,_⟩ := hp.optimal_exists (show 0 ≤ T by linarith) x
  have hl := le_of_not_ge (fun h' => he' u y (hi h' u y ho))
  exact ⟨by rw [div_right_comm]; exact (div_le_iff₀' hk).mpr hl,h T hT x hx⟩

theorem fast_slow_disjoint {A : ℝ} : ¬ (fast P x A ∧ slow P x A) := by
  rintro ⟨⟨_,C,μ,_,hμ,h⟩,⟨c,_,hc,_,hi⟩,_⟩
  have ht := (exp_neg_tendsto (half_pos hμ)).const_mul (2*|C|/(μ/2))
  rw [mul_zero] at ht
  obtain ⟨T,hh,⟨he,_⟩,hT,hl⟩ := (h.and (hi.and ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const hc)))).exists
  have hu := taper_div (C := C) (half_pos hμ) hT (show T/2 ≤ T by linarith)
  rw [taper_right _ hT.le] at hu
  have hd := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(μ/2)*T)).le
  rw [mul_assoc C,← Real.exp_add,show -(μ/2)*T + -(μ/2)*T = -μ*T by ring,div_mul_eq_mul_div] at hd
  exact (not_lt_of_ge ((he.trans (le_abs_self _)).trans (hh.trans hd)))
    (div_lt_div_of_pos_right hl hT)

end HeatRigidity
