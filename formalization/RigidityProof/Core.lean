module

public import RigidityProof.CoreScale

/-!
## Oscillation and endpoint labels on the logarithmically truncated interval
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {T R a s t : ℝ} {x b c : H g} {y : Path g} {u : Input g}
  {φ W : H g → ℝ}

def coreLeft (P : Problem g) (k : ℕ) (R a T : ℝ) := delay g R + width P k a T
def coreRight (P : Problem g) (k : ℕ) (a T : ℝ) := T-width P k a T

def coreSet (P : Problem g) (k : ℕ) (R a T : ℝ) :=
  Icc (coreLeft P k R a T) (coreRight P k a T)

structure Core (P : Problem g) (k : ℕ) (R a T : ℝ)
    (x : H g) (u : Input g) (y : Path g) : Prop where
  layer : Layer P k (delay g R) (width P k a T) T x u y
  wide : HeatRigidity.wide P (width P k a T)
  scale : 0 < a
  time : 1 ≤ T

theorem succeeds.core_if (hs : succeeds P k φ) (hp : Model P) (hw : ValueLimit P W)
    (hx : x ∈ initialBall g R) (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, (k:ℝ)*(excessValue P x T-W x) ≤ a/T →
      ∀ u y, Optimal P T x u y → Core P k R a T x u y := by
  have hc := comparison_congr (hs.eq_value hp hw) hs.2.2.1
  filter_upwards [core_fits hp hs.1 a R,eventually_ge_atTop (1:ℝ)] with T h ht
  intro he u y ho
  rw [← width_eq hp hs.1 ha (zero_lt_one.trans_le ht)] at he
  exact ⟨middle_layer hp (comparison_mean hp hs.1 hc) hw hs.1 hc ho hx h.1 h.2.2 he,h.2.1,ha,ht⟩

theorem succeeds.cores (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u y, Optimal P T x u y → Core P k R a T x u y := by
  obtain ⟨W,hw⟩ := hp.has_correction
  obtain ⟨C,hC,h⟩ := hs.upper hp hw (initial_nonneg hp.geometry hx)
  have hk := positive_index hs.1
  have ha := mul_pos hk hC
  refine ⟨_,ha,?_⟩
  filter_upwards [hs.core_if hp hw hx ha,eventually_ge_atTop (8:ℝ)] with T hh ht
  exact hh ((mul_le_mul_of_nonneg_left (h _ ht x hx) hk.le).trans_eq (mul_div_assoc _ _ _).symm)

namespace Core

theorem ends (l : Core P k R a T x u y) :
    coreLeft P k R a T ≤ coreRight P k a T := l.layer.cover.1

theorem subset (l : Core P k R a T x u y) : coreSet P k R a T ⊆ Icc 0 T :=
  Icc_subset_Icc (add_nonneg l.layer.delay l.layer.pos.le) (sub_le_self _ l.layer.pos.le)

theorem time_pos (l : Core P k R a T x u y) : 0 < T := zero_lt_one.trans_le l.time

theorem at_state (l : Core P k R a T x u y) (hp : Model P) (hk : 8 ≤ k)
    (ht : t ∈ coreSet P k R a T) : ∃ b ∈ wells P, ‖y t-b‖ ≤ coreError P k a T := by
  obtain ⟨b,hb,he⟩ := l.layer.point hp hk (h := width P k a T-1)
    ⟨by linarith only [l.layer.width],by linarith⟩ (t := t)
    ⟨by linarith only [show delay g R+width P k a T ≤ t from ht.1],
      by linarith only [show t ≤ T-width P k a T from ht.2]⟩
  have hh : jump P k ≤ reach P k := by linarith only [step_base hp hk,jump_pos hp hk]
  exact ⟨b,hb,he.trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)⟩

theorem energy (l : Core P k R a T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hs : s ∈ coreSet P k R a T) (ht : t ∈ coreSet P k R a T) :
    dissipation P y u s t ≤ 3*(a/T) := by
  have he := l.layer.energy _ (right_mem_Icc.mpr l.layer.pos.le)
  rw [mul_assoc,width_eq hp hk l.scale l.time_pos] at he
  exact (dissipation_mono hp l.layer.opt.1 (add_nonneg l.layer.delay l.layer.pos.le)
    hs.1 ht.2 (sub_le_self _ l.layer.pos.le)).trans he

theorem deviation (l : Core P k R a T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hs : s ∈ coreSet P k R a T) (ht : t ∈ coreSet P k R a T) (hst : s ≤ t)
    (hb : b ∈ wells P) (he : ‖y s-b‖ ≤ coreError P k a T) :
    ‖y t-b‖ ≤ Cs P*coreError P k a T +
      4*Cs P*Real.sqrt (6*a*((t-s)/T+1/T)) := by
  have hy := l.layer.part hp (l.subset hs).1 hst (l.subset ht).2
  have hc := Cs_pos hp
  refine (hy.long hp hb).trans (add_le_add (mul_le_mul_of_nonneg_left he hc.le)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)))
  have hh : 0 ≤ t-s+1 := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l.energy hp hk hs ht)
    (show (0:ℝ) ≤ 2 by norm_num)) hh).trans_eq ?_
  ring

theorem osc (l : Core P k R a T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hs : s ∈ coreSet P k R a T) (ht : t ∈ coreSet P k R a T) (hst : s ≤ t) :
    dist (y s) (y t) ≤ (1+Cs P)*coreError P k a T +
      4*Cs P*Real.sqrt (6*a*((t-s)/T+1/T)) := by
  obtain ⟨b,hb,he⟩ := l.at_state hp hk hs
  rw [dist_comm,dist_eq_norm]
  have hi := norm_sub_le_norm_sub_add_norm_sub (y t) b (y s)
  rw [norm_sub_rev b] at hi
  linarith only [l.deviation hp hk hs ht hst hb he,hi,he]

end Core

end HeatRigidity
