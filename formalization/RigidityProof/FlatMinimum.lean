module

public import RigidityProof.KernelProjection

/-!
## Flat directions and a local quadratic estimate on the inverse graph
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J : E → ℝ} {G : E → E} {f : F → E} {ε : ℝ}

theorem flat_ball (hg : HasStrictFDerivAt (G ∘ f) (0 : F →L[ℝ] E) 0)
    (hε : 0 < ε) :
    ∃ S ∈ 𝓝 (0 : F), ∀ x ∈ S, ∀ y ∈ S, ‖G (f x) - G (f y)‖ ≤ ε * ‖x-y‖ := by
  obtain ⟨S,hS,hh⟩ := hg.approximates_deriv_on_nhds (c := ⟨ε,hε.le⟩) (Or.inr hε)
  exact ⟨S,hS,fun x hx y hy => by simpa using! hh x hx y hy⟩

theorem flat_estimate (hj : ∀ x, HasFDerivAt J (innerSL ℝ (G x)) x)
    (hf : ContDiffAt ℝ 2 f 0) (hg : HasStrictFDerivAt (G ∘ f) (0 : F →L[ℝ] E) 0)
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ Metric.ball (0 : F) δ, ∀ y ∈ Metric.ball (0 : F) δ,
      G (f y) = 0 → J (f x)-J (f y) ≤ ε * ‖x-y‖^2 := by
  let A := ‖fderiv ℝ f 0‖+1
  have ha : 0 < A := by unfold A; positivity
  have hi := (hf.continuousAt_fderiv (by norm_num)).norm.tendsto
  have hh := hi.eventually_lt_const (show ‖fderiv ℝ f 0‖ < A from lt_add_one _)
  obtain ⟨S,hS,hs⟩ := flat_ball hg (div_pos hε ha)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hh.and (hf.eventually (by norm_num))).and (show ∀ᶠ z in 𝓝 (0:F), z ∈ S from hS))
  refine ⟨δ,hδ,fun x hx y hy he => ?_⟩
  let B := Metric.ball (0:F) δ ∩ Metric.closedBall y (dist x y)
  have hc : Convex ℝ B := (convex_ball _ _).inter (convex_closedBall _ _)
  have h₁ : y ∈ B := ⟨hy,Metric.mem_closedBall.mpr ((dist_self _).le.trans dist_nonneg)⟩
  have h₂ : x ∈ B := ⟨hx,Metric.mem_closedBall.mpr le_rfl⟩
  have hp (a) (h : a ∈ B) : HasFDerivAt (J ∘ f) ((innerSL ℝ (G (f a))).comp
      (fderiv ℝ f a)) a :=
    (hj _).comp a ((hd a h.1).1.2.differentiableAt (by norm_num)).hasFDerivAt
  have hq (a) (h : a ∈ B) : ‖(innerSL ℝ (G (f a))).comp (fderiv ℝ f a)‖ ≤ ε*‖x-y‖ := by
    have hv := hs a (hd _ h.1).2 y (hd _ hy).2
    rw [he,sub_zero] at hv
    have hr := Metric.mem_closedBall.mp h.2
    rw [dist_eq_norm,dist_eq_norm] at hr
    have hr' := hv.trans (mul_le_mul_of_nonneg_left hr (div_pos hε ha).le)
    have hk := (innerSL ℝ).le_of_opNorm_le (norm_innerSL_le ℝ) (G (f a))
    rw [one_mul] at hk
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hk.trans hr')
      (hd _ h.1).1.1.le (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
  have hu := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun a h => (hp a h).hasFDerivWithinAt) hq h₁ h₂
  rw [Real.norm_eq_abs,mul_assoc,← sq] at hu
  exact (le_abs_self _).trans hu


variable {m K : ℝ} {x : E} {q : E → F}

omit [InnerProductSpace ℝ E] in
theorem close_witness (hJ : ContinuousAt J x) (hm : J x = m)
    (hg : ∀ᶠ v in 𝓝 x, ∃ w, J w = m ∧ ‖v-w‖^2 ≤ K * (J v-m))
    {S : Set E} (hs : S ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 x, ∃ w ∈ S, J w = m ∧ ‖v-w‖^2 ≤ K * (J v-m) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hs
  have ht := ((hJ.tendsto.sub_const m).const_mul K).sqrt
  rw [hm,sub_self,mul_zero,Real.sqrt_zero] at ht
  filter_upwards [hg,ht.eventually_lt_const (half_pos hδ),Metric.ball_mem_nhds x (half_pos hδ)]
    with v hv he hr
  obtain ⟨w,hw,hh⟩ := hv
  refine ⟨w,hd (Metric.mem_ball.mpr ?_),hw,hh⟩
  have hi := (Real.le_sqrt_of_sq_le hh).trans_lt he
  rw [← dist_eq_norm,dist_comm] at hi
  exact (dist_triangle w v x).trans_lt (by linarith only [hi,Metric.mem_ball.mp hr])

theorem flat_graph (hj : ∀ u, HasFDerivAt J (innerSL ℝ (G u)) u)
    (hm : J x = m) (hk : 0 < K) (hmin : ∀ v, J v = m → G v = 0)
    (hg : ∀ᶠ v in 𝓝 x, ∃ w, J w = m ∧ ‖v-w‖^2 ≤ K * (J v-m))
    (hf : ContDiffAt ℝ 2 f 0) (h₀ : f 0 = x)
    (hd : HasStrictFDerivAt (G ∘ f) (0 : F →L[ℝ] E) 0)
    (hq : ContDiffAt ℝ 2 q x) (hx : q x = 0)
    (h₁ : ∀ᶠ a in 𝓝 0, q (f a) = a)
    (h₂ : ∀ᶠ v in 𝓝 x, J v = m → f (q v) = v) :
    ∀ᶠ a in 𝓝 0, J (f a) = m := by
  obtain ⟨C,S,hS,hc⟩ := (hq.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).exists_lipschitzOnWith
  let L := (C:ℝ)+1
  have hL : 0 < L := by unfold L; positivity
  let e := 1 / (2*K*L^2)
  obtain ⟨δ,hδ,hh⟩ := flat_estimate hj hf hd (show 0 < e by unfold e; positivity)
  have ht := hq.continuousAt.tendsto
  rw [hx] at ht
  have hu := close_witness (hj x).continuousAt hm hg
    (inter_mem hS (inter_mem (ht (Metric.ball_mem_nhds 0 hδ)) (show
      {v | J v = m → f (q v) = v} ∈ 𝓝 x from h₂)))
  have hv := hf.continuousAt.tendsto
  rw [h₀] at hv
  filter_upwards [hv.eventually hu,h₁,hv hS,Metric.ball_mem_nhds 0 hδ] with a ha he hs hδ'
  obtain ⟨w,⟨hw,hw',hw''⟩,h,hi⟩ := ha
  have hwq : f (q w) = w := hw'' h
  have ha' := hh _ hδ' _ hw' (by rw [hwq]; exact hmin _ h)
  rw [hwq,h] at ha'
  have hb := hc.dist_le_mul _ hs _ hw
  rw [he,dist_eq_norm,dist_eq_norm] at hb
  have hd' := pow_le_pow_left₀ (norm_nonneg _) (hb.trans
    (mul_le_mul_of_nonneg_right (show (C:ℝ) ≤ L from le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))) 2
  rw [mul_pow] at hd'
  unfold e at ha'
  rw [one_div,le_inv_mul_iff₀ (by positivity)] at ha'
  have hn : ‖f a-w‖^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
    linarith only [ha',hd',mul_le_mul_of_nonneg_left hi (sq_nonneg L)]
  rwa [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))]

end HeatRigidity
