module

public import RigidityProof.Depth

/-!
## Explicit unit and geometric-series constants in Section 9.2
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {h x y : ℝ}

def jump (P : Problem g) (k : ℕ) := L P * Real.sqrt (2*B P) * (k:ℝ)
def reach (P : Problem g) (k : ℕ) := Ky P * (k:ℝ)^3

theorem jump_pos (hp : Model P) (hk : 8 ≤ k) : 0 < jump P k :=
  mul_pos (mul_pos (L_pos hp) (Real.sqrt_pos_of_pos (mul_pos two_pos (B_pos hp))))
    (positive_index hk)

theorem reach_pos (hp : Model P) (hk : 8 ≤ k) : 0 < reach P k := by
  have h₁ := L_pos hp
  have h₂ := B_pos hp
  have h₃ := positive_index hk
  have h₄ := α₀_pos hp
  unfold reach Ky
  positivity

theorem reach_eq (hp : Model P) (hk : 8 ≤ k) :
    reach P k * (speed P k / 2) = jump P k := by
  have h₁ := positive_index hk
  have h₂ := α₀_pos hp
  rw [← show depthRate P k / 2 = speed P k by rw [depthRate_eq]; ring]
  unfold reach depthRate Ky jump
  field_simp
  ring

theorem speed_le (hp : Model P) (hk : 8 ≤ k) :
    speed P k ≤ 1 ∧ speed P k ≤ lam g/2 ∧ speed P k ≤ a P := by
  have hh := (speed_budget hp hk).1
  rw [depthRate_eq] at hh
  have hv := speed_pos hp hk
  exact ⟨by linarith only [hh,hv,show μ₀ g ≤ 1 from min_le_left ..],
    by linarith only [hh,hv,show μ₀ g ≤ lam g/2 from min_le_right ..],
    div_le_self (a_pos hp).le (one_le_pow₀ (index_one hk))⟩

theorem exp_step {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    Real.exp (-v) + v/2 ≤ 1 := by
  have h := Real.add_one_le_exp v
  rw [Real.exp_neg,← one_div]
  have hh := one_div_le_one_div_of_le (show 0 < v+1 by positivity) h
  suffices 1/(v+1) ≤ 1-v/2 from by linarith only [hh,this]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hv,hv']

theorem jump_le (hp : Model P) (hk : 8 ≤ k) :
    4*Cs P*Real.sqrt (3*mass P k) ≤ jump P k := by
  have hc := Cs_pos hp
  have hb := B_pos hp
  have hk' := positive_index hk
  have he := (L_budget hp).2.2.2.1
  have hh := pow_le_pow_left₀ (show 0 ≤ 6*Cs P by positivity) he 2
  apply le_of_sq_le_sq _ (jump_pos hp hk).le
  unfold jump mass
  simp only [mul_pow,Real.sq_sqrt (show 0 ≤ 2*B P by positivity),
    Real.sq_sqrt (show 0 ≤ 3*(B P*(k:ℝ)^2) by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*B P*(k:ℝ)^2 by positivity),
    show 0 ≤ (Cs P)^2 * B P * (k:ℝ)^2 by positivity]

theorem jump_decay (hp : Model P) (hk : 8 ≤ k)
    (he : x ≤ 3*mass P k*Real.exp (-(depthRate P k*h))) :
    4*Cs P*Real.sqrt x ≤ jump P k * Real.exp (-speed P k*h) := by
  rw [depthRate_eq,show -(2*speed P k*h) = -speed P k*h + -speed P k*h by ring,
    Real.exp_add,← sq] at he
  have hl := zero_le_one.trans (mass_one hp hk)
  have ht := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.exp_pos _).le] at ht
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) (Cs_pos hp).le)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (jump_le hp hk) (Real.exp_pos _).le

theorem layer_step (hp : Model P) (hk : 8 ≤ k) (h : ℝ) :
    jump P k * Real.exp (-speed P k*h) + reach P k * Real.exp (-speed P k*(h+1)) ≤
      reach P k * Real.exp (-speed P k*h) := by
  have hh := exp_step (speed_pos hp hk) (speed_le hp hk).1
  rw [mul_add,mul_one,Real.exp_add,← reach_eq hp hk]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (reach_pos hp hk).le
    (Real.exp_pos (-speed P k*h)).le)]

theorem step_base (hp : Model P) (hk : 8 ≤ k) :
    2*jump P k ≤ reach P k := by
  rw [← reach_eq hp hk]
  linarith only [mul_le_mul_of_nonneg_left (speed_le hp hk).1 (reach_pos hp hk).le]


theorem layer_sum (hp : Model P) (hk : 8 ≤ k) {r i : ℝ} {Y : ℝ → H g} {b : H g}
    (he : ‖Y r-b‖ ≤ jump P k * Real.exp (-speed P k*(r-i)))
    (hf : ∀ a t : ℝ, i ≤ a → a ≤ t → t ≤ r → t-a ≤ 1 →
      ‖Y a-Y t‖ ≤ jump P k * Real.exp (-speed P k*(a-i)))
    (hh : h ∈ Icc i r) :
    ‖Y h-b‖ ≤ reach P k * Real.exp (-speed P k*(h-i)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r-h)
  induction n generalizing h with
  | zero => norm_num at hn; linarith [hh.2]
  | succ n ih =>
    by_cases hw : r-h ≤ 1
    · have hv := speed_pos hp hk
      have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show
        -speed P k*(r-i) ≤ -speed P k*(h-i) by nlinarith only [hh.2,hv]))
        (jump_pos hp hk).le
      linarith only [he,h₁,hf h r hh.1 hh.2 le_rfl hw,norm_sub_le_norm_sub_add_norm_sub (Y h) (Y r) b,
        mul_le_mul_of_nonneg_right (step_base hp hk) (Real.exp_pos (-speed P k*(h-i))).le]
    have ht : h+1 ≤ r := by linarith
    have hi := ih ⟨by linarith [hh.1],ht⟩ (by push_cast at hn; linarith)
    rw [show h+1-i = h-i+1 by ring] at hi
    exact (norm_sub_le_norm_sub_add_norm_sub (Y h) (Y (h+1)) b).trans ((add_le_add
      (hf h (h+1) hh.1 (by linarith) ht (by linarith)) hi).trans (layer_step hp hk (h-i)))

end HeatRigidity
