module

public import RigidityProof.SharpEnergy
public import RigidityProof.SharpAdjoint

/-!
## Cost on windows and the sizes of controlled arcs (§3.3)

The proof uses a supremum over short actions. Both endpoint cuts will be
chosen by the state energy integral. This avoids a convolution supremum.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds
variable {T s t a b S M J q : ℝ} {x : H g} {y : Path g} {u : Input g}

def τ (g : Geometry) := 1 / firstRate g

theorem τ_pos (hg : Allowed g) : 0 < τ g := one_div_pos.mpr (firstRate_pos hg)

theorem action_nonneg (hp : Model P) (u : Input g) (y : Path g) (s t : ℝ) :
    0 ≤ action P u y s t := integral_nonneg fun _ => hp.running_nonneg _ _

theorem action_mono (hp : Model P) (hy : Heat P T x u y) (ha : 0 ≤ a)
    (hs : a ≤ s) (ht : t ≤ b) (hb : b ≤ T) :
    action P u y s t ≤ action P u y a b :=
  integral_mono_measure (dt_mono hs ht) (Eventually.of_forall fun _ => hp.running_nonneg _ _)
    ((hy.running_integrable hp).mono_measure (dt_mono ha hb))

theorem local_energy (hp : Model P) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖y t‖^2 + firstRate g * (∫ r, ‖y r‖^2 ∂dt s t) ≤
      ‖y s‖^2 + 2*τ g * action P u y s t := by
  have h := hy.part hp.geometry hs hst ht
  have hi := sharp_dissipation hp h ((Steady.zero hp).heat hp.geometry h.1)
  simp only [sub_zero,offset_end] at hi
  rw [show (∫ r, ‖offset s y r‖^2 ∂dt 0 (t-s)) = _ from
    part_integral (fun r => ‖y r‖^2) s t] at hi
  have hm := h.effort_le hp
  rw [part_cost] at hm
  apply hi.trans
  apply add_le_add_right
  exact (div_le_div_of_nonneg_right hm (firstRate_pos hp.geometry).le).trans_eq (by
    unfold τ; ring)

def segments (P : Problem g) (u : Input g) (y : Path g) (T J : ℝ) : Set ℝ :=
  {w | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t-s ≤ J ∧ w = 4*τ g * action P u y s t}

def maxAction (P : Problem g) (u : Input g) (y : Path g) (T J : ℝ) :=
  sSup (segments P u y T J)

theorem segment_exists (hy : Heat P T x u y) (hj : 0 ≤ J) : 0 ∈ segments P u y T J :=
  ⟨0,0,le_rfl,le_rfl,hy.1,by simpa,by simp [action,dt_same]⟩

theorem segments_bdd (hp : Model P) (hy : Heat P T x u y) (J : ℝ) :
    BddAbove (segments P u y T J) := by
  refine ⟨4*τ g * action P u y 0 T,?_⟩
  rintro _ ⟨s,t,hs,_,ht,_,rfl⟩
  exact mul_le_mul_of_nonneg_left (action_mono hp hy le_rfl hs ht le_rfl)
    (mul_nonneg (by norm_num) (τ_pos hp.geometry).le)

theorem maxAction_nonneg (hp : Model P) (hy : Heat P T x u y) (hj : 0 ≤ J) :
    0 ≤ maxAction P u y T J := le_csSup (segments_bdd hp hy J) (segment_exists hy hj)

theorem window_energy (hp : Model P) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hj : t-s ≤ J) :
    ‖y t‖^2 + firstRate g * (∫ r, ‖y r‖^2 ∂dt s t) ≤
      ‖y s‖^2 + maxAction P u y T J/2 := by
  have hi := le_csSup (segments_bdd hp hy J) (show 4*τ g * action P u y s t ∈ segments P u y T J
    from ⟨s,t,hs,hst,ht,hj,rfl⟩)
  unfold maxAction
  linarith only [hi,local_energy hp hy hs hst ht]

theorem window_peak (hp : Model P) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hj : t-s ≤ J) :
    ‖y t‖^2 ≤ ‖y s‖^2 + maxAction P u y T J/2 :=
  (le_add_of_nonneg_right (mul_nonneg (firstRate_pos hp.geometry).le
    (integral_nonneg fun _ => sq_nonneg _))).trans (window_energy hp hy hs hst ht hj)

def width (g : Geometry) (q : ℝ) := 2*τ g*q^2

theorem width_pos (hg : Allowed g) (hq : 0 < q) : 0 < width g q := by
  have h := τ_pos hg
  unfold width; positivity

theorem small_state (hp : Model P) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (ht : t ≤ T) (hq : 0 < q) (hlen : t-s = width g q)
    {D : ℝ} (hD : 0 ≤ D)
    (hB : ‖y s‖^2 + maxAction P u y T (width g q)/2 ≤ 2*(q*D)^2) :
    ∃ a ∈ Icc s t, ‖y a‖ ≤ D := by
  have hst := sub_pos.mp (hlen.symm ▸ width_pos hp.geometry hq : 0 < t-s)
  have hi := window_energy hp hy hs hst.le ht hlen.le
  apply hy.small_phase hs hst ht hD
  apply le_of_mul_le_mul_left _ (firstRate_pos hp.geometry)
  refine (le_add_of_nonneg_left (sq_nonneg (‖y t‖))).trans
    (hi.trans (hB.trans_eq ?_))
  rw [hlen,width,τ]
  have h := firstRate_pos hp.geometry
  field_simp

end Bounds

end HeatRigidity
