module

public import RigidityProof.UnitMotion

/-!
## Summing adjacent unit bounds with the overlap counted twice
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {s t : ℝ} {b : H g} {y : Path g} {u : Input g}

theorem sqrt_step {d A B : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Real.sqrt (d*A) + Real.sqrt B ≤ Real.sqrt ((d+1)*(A+B)) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.sqrt_mul hd,add_sq,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt ha,Real.sq_sqrt hb]
  have h := sq_nonneg (Real.sqrt A - Real.sqrt d * Real.sqrt B)
  rw [sub_sq,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hd,Real.sq_sqrt hb] at h
  linarith only [h]

def pairedSum (P : Problem g) (y : Path g) (u : Input g) (s t : ℝ) :=
  dissipation P y u s t + dissipation P y u s (max s (t-1))

theorem pairedSum_nonneg (P : Problem g) (y : Path g) (u : Input g) (s t : ℝ) :
    0 ≤ pairedSum P y u s t := add_nonneg (dissipation_nonneg ..) (dissipation_nonneg ..)

theorem paired_step (hy : Segment P u y s t) (hp : Model P) (hl : 2 ≤ t-s) :
    pairedSum P y u s (t-1) + dissipation P y u (t-1-1) t = pairedSum P y u s t := by
  unfold pairedSum
  rw [max_eq_right (by linarith : s ≤ t-1-1),max_eq_right (by linarith : s ≤ t-1),
    add_assoc,hy.add hp ⟨by linarith,by linarith⟩,add_comm]

theorem Segment.accumulate (hp : Model P) (hb : b ∈ wells P) (n : ℕ)
    (hy : Segment P u y s t) (hl : t-s ≤ n) :
    ‖y t-b‖ ≤ Cs P * ‖y s-b‖ +
      4 * Cs P * Real.sqrt ((t-s+1)*pairedSum P y u s t) := by
  have hc := Cs_pos hp
  induction n generalizing t with
  | zero =>
    norm_num at hl
    have h : t = s := le_antisymm hl hy.order
    subst t
    simpa only [sub_self,zero_add,one_mul,pairedSum,max_eq_left
      (sub_le_self s zero_le_one),dissipation,dt_same,integral_zero_measure,
      add_zero,Real.sqrt_zero,mul_zero,mul_add] using hy.short hp hb (by linarith)
  | succ n ih =>
    by_cases h : t-s ≤ 2
    · have he := hy.short hp hb h
      rw [mul_add] at he
      apply he.trans
      apply add_le_add le_rfl
      exact mul_le_mul (by linarith only [hc]) (Real.sqrt_le_sqrt
        ((le_add_of_nonneg_right (dissipation_nonneg P y u s (max s (t-1)))).trans
          (le_mul_of_one_le_left (pairedSum_nonneg ..) (by linarith only [hy.order]))))
        (Real.sqrt_nonneg _) (by positivity)
    have ht := hy.part hp.geometry le_rfl (by linarith : s ≤ t-1) (by linarith)
    have hi := ih ht (by push_cast at hl; linarith only [hl])
    have hh := (hy.part hp.geometry (by linarith : s ≤ t-1-1)
      (by linarith : t-1-1 ≤ t) le_rfl).swing hp (by linarith) (by linarith)
    have hs := sqrt_step (d := t-s) (sub_nonneg.mpr hy.order)
      (pairedSum_nonneg P y u s (t-1)) (dissipation_nonneg P y u (t-1-1) t)
    rw [paired_step hy hp (by linarith)] at hs
    rw [show t-1-s+1 = t-s by ring] at hi
    linarith only [norm_sub_le_norm_sub_add_norm_sub (y t) (y (t-1)) b,hi,hh,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*Cs P by positivity)]

theorem Segment.long (hy : Segment P u y s t) (hp : Model P) (hb : b ∈ wells P) :
    ‖y t-b‖ ≤ Cs P * ‖y s-b‖ +
      4 * Cs P * Real.sqrt ((t-s+1)*(2*dissipation P y u s t)) := by
  have h₀ := sub_nonneg.mpr hy.order
  apply (accumulate hp hb _ hy (Nat.le_ceil (t-s))).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Cs_pos hp).le)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  exact add_le_add le_rfl (hy.mono hp le_rfl (max_le hy.order (sub_le_self _ zero_le_one)))

end HeatRigidity
