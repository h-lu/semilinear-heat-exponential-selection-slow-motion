module

public import RigidityProof.WindowEnergy

/-!
## Small cuts for all energy windows with the initial and terminal exceptions
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds
variable {T s t S M J q D : ℝ} {x : H g} {y : Path g} {u : Input g}

theorem window_state (hp : Model P) (hy : Heat P T x u y) (hq : 2 ≤ q) (ht : t ∈ Icc 0 T) :
    ‖y t‖^2 ≤ ‖x‖^2 + maxAction P u y T (width g q) := by
  obtain ⟨r,hr,hS⟩ := hy.max_state
  refine (pow_le_pow_left₀ (norm_nonneg _) (hS t ht) 2).trans ?_
  have hq' : 0 < q := by linarith
  have hj := width_pos hp.geometry hq'
  have hm := maxAction_nonneg hp hy hj.le
  rcases le_or_gt r (width g q) with h|h
  · have hi := window_peak hp hy le_rfl hr.1 hr.2 (J := width g q) (by rwa [sub_zero])
    rw [hy.2.2.2.1] at hi
    linarith only [hi,hm]
  by_contra! hn
  have ha := sub_nonneg.mpr h.le
  have hl : r - (r-width g q) = width g q := sub_sub_cancel _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg (y r))
    (show ‖y r‖ ≤ q*(‖y r‖/2) from by
      linarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg (y r))]) 2
  obtain ⟨a,ha',hw⟩ := small_state hp hy ha hr.2 hq' hl
    (D := ‖y r‖/2) (by positivity) (by
      have he := pow_le_pow_left₀ (norm_nonneg _)
        (hS _ ⟨ha,(sub_le_self _ hj.le).trans hr.2⟩) 2
      linarith only [he,hsq,hn,sq_nonneg ‖x‖,hm])
  have hi := window_peak hp hy (ha.trans ha'.1) ha'.2 hr.2
    (show r-a ≤ width g q by linarith only [ha'.1])
  linarith only [hi,hn,pow_le_pow_left₀ (norm_nonneg _) hw 2,sq_nonneg ‖x‖,hm]

theorem energy_cuts (hp : Model P) (hy : Heat P T x u y) (hq : 0 < q)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hD : 0 ≤ D) (hx : ‖x‖ ≤ D)
    (hS : StateBound y T (q*D)) (hm : maxAction P u y T (width g q) ≤ (q*D)^2) :
    ∃ a b, 0 ≤ a ∧ a ≤ s ∧ t ≤ b ∧ b ≤ T ∧ b-a ≤ t-s+2*width g q ∧
      ‖y a‖ ≤ D ∧ (b = T ∨ ‖y b‖ ≤ D) := by
  have hj := width_pos hp.geometry hq
  have hsmall (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖y r‖^2 + maxAction P u y T (width g q)/2 ≤ 2*(q*D)^2 := by
    linarith only [hm,pow_le_pow_left₀ (norm_nonneg _) (hS _ hr) 2,sq_nonneg (q*D)]
  obtain ⟨a,ha,has,hl,hya⟩ : ∃ a, 0 ≤ a ∧ a ≤ s ∧ s-a ≤ width g q ∧ ‖y a‖ ≤ D := by
    rcases le_or_gt s (width g q) with h|h
    · exact ⟨0,le_rfl,hs,by simpa,by rwa [hy.2.2.2.1]⟩
    have h₀ := sub_nonneg.mpr h.le
    obtain ⟨a,ha,hw⟩ := small_state hp hy h₀ (hst.trans ht) hq (sub_sub_cancel _ _) hD
      (hsmall _ ⟨h₀,(sub_le_self _ hj.le).trans (hst.trans ht)⟩)
    exact ⟨a,h₀.trans ha.1,ha.2,by linarith only [ha.1],hw⟩
  rcases le_or_gt T (t+width g q) with h|h
  · exact ⟨a,T,ha,has,ht,le_rfl,by linarith only [h,hl],hya,Or.inl rfl⟩
  obtain ⟨b,hb,hw⟩ := small_state hp hy (hs.trans hst) h.le hq (add_sub_cancel_left _ _)
    hD (hsmall _ ⟨hs.trans hst,ht⟩)
  exact ⟨a,b,ha,has,hb.1,hb.2.trans h.le,by linarith only [hl,hb.2],hya,Or.inr hw⟩

end Bounds

end HeatRigidity
