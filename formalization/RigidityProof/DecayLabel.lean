module

public import RigidityProof.Margin

/-!
## A common label from exponentially small dissipation
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {T t s h K μ : ℝ} {b x : H g} {u : Input g} {y : Path g} {k : ℕ}

theorem choose_scale (hp : Model P) (K : ℝ) (hμ : 0 < μ) :
    ∃ k : ℕ, 8 ≤ k ∧ ∀ h : ℝ, 0 ≤ h →
      K*Real.exp (-μ*h) ≤ 3*mass P k*Real.exp (-(depthRate P k*h)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 8 (max (K/B P) (α₀ P/μ)))
  have hh : 8 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have h₁ := (le_max_right _ _).trans hk.le
  have ht : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [index_one hh]
  have hc : K ≤ mass P k := (div_le_iff₀' (B_pos hp)).mp
    ((le_max_left _ _).trans (h₁.trans ht))
  have hd : depthRate P k ≤ μ := (div_le_iff₀ (sq_pos_of_pos (positive_index hh))).mpr
    ((div_le_iff₀' hμ).mp ((le_max_right _ _).trans (h₁.trans ht)))
  refine ⟨k,hh,fun h h₀ => ?_⟩
  have hm := mass_one hp hh
  exact mul_le_mul (by linarith only [hc,hm]) (Real.exp_le_exp.mpr (by
    rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hd h₀))) (Real.exp_pos _).le
    (by linarith only [hm])

theorem swing_start (hp : Model P) (hb : b ∈ wells P) (hy : Heat P T b u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hi : t-s ≤ 1) :
    ‖y t-y s‖ ≤ 4*Cs P*Real.sqrt (dissipation P y u 0 t) := by
  rcases le_total 1 s with h | h
  · have hz : Segment P u y (s-1) t := hy.part hp.geometry (sub_nonneg.mpr h)
      ((sub_le_self _ zero_le_one).trans hst) ht
    exact (hz.swing hp hst hi).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (dissipation_mono hp hy le_rfl (sub_nonneg.mpr h) le_rfl ht))
      (mul_nonneg (by norm_num) (Cs_pos hp).le))
  have hh (r : ℝ) (hr : r ∈ Icc 0 t) : ‖y r-b‖ ≤ Cs P*Real.sqrt (dissipation P y u 0 t) := by
    have he := (segment_zero hp hy ⟨hr.1,hr.2.trans ht⟩).short hp hb (by linarith only [h,hi,hr.2])
    rw [hy.2.2.2.1,sub_self,norm_zero,zero_add] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (dissipation_mono hp hy le_rfl le_rfl hr.2 ht)) (Cs_pos hp).le)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (y t) b (y s)
  rw [norm_sub_rev b] at h₁
  linarith only [h₁,hh s ⟨hs,hst⟩,hh t (right_mem_Icc.mpr (hs.trans hst)),norm_nonneg (y s-b)]

theorem terminal_label (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) (hy : Heat P T b u y)
    (hd : ∀ h ∈ Icc 0 T, dissipation P y u 0 (T-h) ≤ 3*mass P k*Real.exp (-(depthRate P k*h))) :
    NearLabel (reach P k) (speed P k) T (fun t => T-t) y b := by
  have hi : ‖y (T-T)-b‖ ≤ jump P k * Real.exp (-speed P k*(T-0)) := by
    rw [sub_self,hy.2.2.2.1,sub_self,norm_zero]
    exact mul_nonneg (jump_pos hp hk).le (Real.exp_pos _).le
  have hh (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (hw : t-a ≤ 1) :
      ‖y (T-a)-y (T-t)‖ ≤ jump P k * Real.exp (-speed P k*(a-0)) := by
    rw [sub_zero]
    exact (swing_start hp hb hy (sub_nonneg.mpr ht) (sub_le_sub_left hat T) (sub_le_self _ ha)
      (by linarith only [hw])).trans (jump_decay hp hk (hd a ⟨ha,hat.trans ht⟩))
  intro t ht _
  have h := layer_sum (Y := fun a => y (T-a)) hp hk hi hh
    (show T-t ∈ Icc 0 T from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  rw [sub_sub_cancel,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_self _ zero_le_one) (neg_nonpos.mpr
      (speed_pos hp hk).le))) (reach_pos hp hk).le)


theorem central_label (hp : Model P) (hk : 8 ≤ k) (hy : Heat P T x u y)
    (hd : ∀ h ∈ Icc 0 (T/2), dissipation P y u h (T-h) ≤
      3*mass P k*Real.exp (-(depthRate P k*h))) :
    ∃ b ∈ wells P, NearLabel (reach P k) (speed P k) T (fun t => min t (T-t)) y b := by
  obtain ⟨b,hb,he⟩ := hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (y (T/2))
  refine ⟨b,hb,?_⟩
  have hj {h s t : ℝ} (hh : h ∈ Icc 0 (T/2)) (hs : h ≤ s) (ht : t ≤ T-h) :
      4*Cs P*Real.sqrt (dissipation P y u s t) ≤ jump P k*Real.exp (-speed P k*h) :=
    jump_decay hp hk ((dissipation_mono hp hy hh.1 hs ht (sub_le_self _ hh.1)).trans (hd h hh))
  intro t ht hr
  dsimp only at hr ⊢
  have hl := (le_min_iff.mp hr).1
  have hu := (le_min_iff.mp hr).2
  have ha : 0 ≤ T/2-1 := by linarith
  have hi : ‖y (T/2)-b‖ ≤ jump P k*Real.exp (-speed P k*(T/2-1)) := by
    have hz : Segment P u y (T/2-1) (T/2) := hy.part hp.geometry ha (by linarith) (by linarith)
    rw [← dist_eq_norm,← he]
    refine (hz.near hp).trans (le_trans ?_ (hj (t := T/2) ⟨ha,by linarith⟩ le_rfl (by linarith)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Cs_pos hp).le) (Real.sqrt_nonneg _)
  rcases le_total t (T-t) with h|h
  · rw [min_eq_left h]
    refine layer_sum hp hk hi ?_ ⟨hl,by linarith⟩
    intro a r ha har hr hw
    have hz : Segment P u y (a-1) r := hy.part hp.geometry (by linarith) (by linarith) (by linarith)
    rw [norm_sub_rev]
    exact (hz.swing hp har hw).trans
      (hj (h := a-1) ⟨by linarith only [ha],by linarith only [har,hr]⟩ le_rfl (by linarith only [har,hr]))
  rw [min_eq_right h]
  have hh : ‖y (T-T/2)-b‖ ≤ jump P k*Real.exp (-speed P k*(T/2-1)) := by
    rwa [show T-T/2 = T/2 by ring]
  suffices ‖y (T-(T-t))-b‖ ≤ reach P k*Real.exp (-speed P k*(T-t-1)) by
    rwa [sub_sub_cancel] at this
  refine layer_sum (Y := fun a => y (T-a)) hp hk hh ?_ ⟨hu,by linarith⟩
  intro a r ha har hr hw
  have hz : Segment P u y (T-r-1) (T-a) := hy.part hp.geometry
    (by linarith) (by linarith) (by linarith)
  exact (hz.swing hp (sub_le_sub_left har T) (by linarith only [hw])).trans
    (hj (h := a-1) ⟨by linarith only [ha],by linarith only [har,hr]⟩
      (by linarith only [har,hr]) (by linarith))

end HeatRigidity
