module

public import RigidityProof.Layer

/-!
## One steady label for each end of a finite optimizer
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r T h t : ℝ} {x b c : H g} {y : Path g} {u : Input g}

def LeftAt (P : Problem g) (k : ℕ) (d r : ℝ) (y : Path g) (b : H g) :=
  b ∈ wells P ∧ ∀ h ∈ Icc 1 r,
    ‖y (d+h)-b‖ ≤ reach P k * Real.exp (-speed P k*(h-1))

def RightAt (P : Problem g) (k : ℕ) (T r : ℝ) (y : Path g) (c : H g) :=
  c ∈ wells P ∧ ∀ h ∈ Icc 0 r,
    ‖y (T-h)-c‖ ≤ reach P k * Real.exp (-speed P k*h)

theorem Layer.point (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hh : h ∈ Icc 0 r) (ht : t ∈ Icc (d+h+1) (T-h)) :
    ∃ b ∈ wells P, ‖y t-b‖ ≤ jump P k * Real.exp (-speed P k*h) := by
  have hl : d+h ≤ t-1 := by linarith only [ht.1]
  have hs := (add_nonneg l.delay hh.1).trans hl
  have hy := l.part hp hs (sub_le_self t zero_le_one) (ht.2.trans (sub_le_self _ hh.1))
  obtain ⟨b,hb,he⟩ := hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (y t)
  refine ⟨b,hb,?_⟩
  rw [← dist_eq_norm,← he]
  refine (hy.near hp).trans (le_trans ?_ (l.jumps hp hk hh hl ht.2))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Cs_pos hp).le) (Real.sqrt_nonneg _)

theorem Layer.left (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k) :
    ∃ b, LeftAt P k d r y b := by
  obtain ⟨b,hb,he⟩ := l.point hp hk (h := r-1)
    ⟨by linarith only [l.width],by linarith⟩ (t := d+r)
    ⟨by linarith,by linarith only [l.span,l.width]⟩
  refine ⟨b,hb,fun h hh => layer_sum (Y := fun a => y (d+a)) hp hk he ?_ hh⟩
  intro a t ha hat ht hi
  have hl : 0 ≤ d+a-1 := by linarith only [ha,l.delay]
  have hs : d+a ≤ d+t := by linarith
  have hh' : d+t ≤ T-(a-1) := by linarith only [l.span,l.width,hat,ht]
  have hy := l.part hp hl ((sub_le_self _ zero_le_one).trans hs) (hh'.trans (by linarith))
  rw [norm_sub_rev]
  exact (hy.swing hp hs (by linarith only [hi])).trans
    (l.jumps hp hk ⟨by linarith only [ha],by linarith only [hat,ht]⟩ (by linarith) hh')

theorem Layer.right (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k) :
    ∃ c, RightAt P k T r y c := by
  obtain ⟨c,hc,he⟩ := l.point hp hk (right_mem_Icc.mpr l.pos.le) (t := T-r)
    ⟨by linarith only [l.span,l.width],le_rfl⟩
  refine ⟨c,hc,fun h hh => ?_⟩
  suffices ‖y (T-h)-c‖ ≤ reach P k * Real.exp (-speed P k*(h-0)) by simpa using this
  apply layer_sum (Y := fun a => y (T-a)) hp hk (by simpa using he) _ hh
  intro a t ha hat ht hi
  have hl : d+a ≤ T-t-1 := by linarith only [hat,ht,l.width,l.span]
  have hs := sub_le_sub_left hat T
  have hy := l.part hp ((add_nonneg l.delay ha).trans hl)
    ((sub_le_self _ zero_le_one).trans hs) (sub_le_self _ ha)
  rw [sub_zero]
  exact (hy.swing hp hs (by linarith only [hi])).trans
    (l.jumps hp hk ⟨ha,hat.trans ht⟩ hl le_rfl)

theorem LeftAt.last (he : LeftAt P k d r y b) (hr : 1 ≤ r) :
    ‖y (d+r)-b‖ ≤ reach P k * Real.exp (-speed P k*(r-1)) := he.2 _ (right_mem_Icc.mpr hr)

theorem RightAt.last (he : RightAt P k T r y c) (hr : 0 ≤ r) :
    ‖y (T-r)-c‖ ≤ reach P k * Real.exp (-speed P k*r) := he.2 _ (right_mem_Icc.mpr hr)

end HeatRigidity
