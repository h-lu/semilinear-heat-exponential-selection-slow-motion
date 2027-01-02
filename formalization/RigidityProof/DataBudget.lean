module

public import RigidityProof.ActionBound

/-!
## Accounting for every factor in the frozen K₀
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds

theorem kd_formula (P : Problem g) :
    Kd P = 32 * (1 + P.β) * (1 + Z₀ P^2) * (1 + τ g)^2 := rfl

theorem kd_pos (hp : Model P) : 0 < Kd P := by
  have h := τ_pos hp.geometry
  have h' := hp.beta_pos
  rw [kd_formula]; positivity

theorem kd_small (hp : Model P) :
    32 * (1 + P.β * τ g ^ 2) * (1 + Z₀ P^2) ≤ Kd P := by
  have ht := τ_pos hp.geometry
  have hβ := hp.beta_pos
  have he : 1 + P.β * τ g ^ 2 ≤ (1 + P.β) * (1 + τ g)^2 := by
    linarith only [ht,hβ,sq_nonneg (τ g),mul_pos hβ ht]
  rw [kd_formula]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 + Z₀ P^2)]

theorem kd_ge (hp : Model P) : 32 ≤ Kd P := by
  have hb := hp.beta_pos
  exact le_trans ((le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_right (mul_nonneg hp.beta_pos.le (sq_nonneg (τ g))))).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg (Z₀ P)))))
    (kd_small hp)

theorem kd_mixed (hp : Model P) : 32 * P.β * τ g * Z₀ P ^ 2 ≤ Kd P := by
  rw [kd_formula]
  have ht := τ_pos hp.geometry
  have hb := hp.beta_pos
  rw [mul_right_comm (32*P.β)]
  exact mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (by positivity))
    (by linarith only [sq_nonneg (τ g),ht]) ht.le (by positivity)

theorem kd_load (hp : Model P) : P.β * τ g ^ 2 * Z₀ P ^ 2 ≤ Kd P := by
  have hb := hp.beta_pos
  exact le_trans (mul_le_mul (by
    linarith only [mul_nonneg hp.beta_pos.le (sq_nonneg (τ g))] :
      P.β * τ g ^ 2 ≤ 32 * (1 + P.β * τ g ^ 2))
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (by positivity)) (kd_small hp)

theorem ratio_square (hp : Model P) :
    (ratio P)^2 * (1 + Z₀ P^2) ≤ 4 * Kd P^2 := by
  have hb := hp.beta_pos
  have h1 : ratio P * (1 + Z₀ P ^ 2) ≤ 2 * Kd P := by
    unfold ratio
    linarith only [kd_small hp]
  have h2 : 0 ≤ ratio P * (1 + Z₀ P ^ 2) := by unfold ratio; positivity
  have hh := pow_le_pow_left₀ h2 h1 2
  have h3 : (ratio P)^2 * (1 + Z₀ P^2) ≤ (ratio P * (1 + Z₀ P^2))^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
      (by decide)) (sq_nonneg _)
  exact h3.trans (hh.trans_eq (by ring))

theorem allowance_le (hp : Model P) (x : H g) :
    allowance P x ≤ 4 * Kd P^2 * (1 + ‖x‖^2) := by
  unfold allowance
  apply le_trans _ (mul_le_mul_of_nonneg_right (ratio_square hp)
    (by positivity : 0 ≤ 1 + ‖x‖^2))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_nonneg (sq_nonneg (Z₀ P)) (sq_nonneg ‖x‖)]

theorem overlap_le (hp : Model P) :
    48 * overlap P ≤ 6 * Kd P^3 * τ g := by
  have ht := τ_pos hp.geometry
  have hb := hp.beta_pos
  have hi := (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right
    (sq_nonneg (Z₀ P)))).trans (ratio_square hp)
  have hs := mul_le_mul hi (kd_mixed hp) (by positivity) (by positivity)
  unfold overlap
  linarith only [mul_le_mul_of_nonneg_right hs ht.le]

def reserve (P : Problem g) := Kd P + 28 * Kd P^2 + 96 * Kd P^3 * τ g

theorem reserve_le (hp : Model P) :
    (1 + τ g^2) * reserve P ≤ K₀ P := by
  have hd := kd_pos hp
  have ht := τ_pos hp.geometry
  have hc : Cd P = 14 * Kd P + 48 * Kd P^2 * τ g := by
    unfold Cd Ld τ lam
    ring
  have hc' : 0 ≤ Cd P := by rw [hc]; positivity
  have he : 2*Cd P ≤ Ce P :=
    le_div_self (by positivity) (exp_gap hp.geometry)
      (sub_le_self _ (Real.exp_pos _).le)
  have hf : 0 ≤ Cf P := add_nonneg zero_le_one (div_nonneg
    ((mul_nonneg zero_le_two hc').trans he) (lam_pos hp.geometry).le)
  have hi : reserve P ≤ Kd P * (1 + Ce P) := by
    unfold reserve
    rw [hc] at he
    linarith only [mul_le_mul_of_nonneg_left he hd.le]
  have hw := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1+τ g^2)
  rw [← mul_assoc] at hw
  rw [show τ g ^ 2 = 1/lam g^2 by unfold τ lam; rw [div_pow,one_pow]] at hw ⊢
  exact hw.trans (le_add_of_nonneg_left (add_nonneg (add_nonneg hc' hf) ht.le))

theorem k_load (hp : Model P) : τ g + P.β * τ g ^ 2 * Z₀ P ^ 2 ≤ K₀ P := by
  have ht := τ_pos hp.geometry
  have hd := kd_pos hp
  apply le_trans _ (reserve_le hp)
  have h₀ : 1 ≤ Kd P := (by norm_num : (1:ℝ) ≤ 32).trans (kd_ge hp)
  have h₁ : τ g ≤ 28 * Kd P^2 + τ g^2 * Kd P := by
    linarith only [ht,sq_nonneg (τ g - 1),one_le_pow₀ h₀ (n := 2),
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg (τ g))]
  unfold reserve
  linarith only [h₁,kd_load hp,show 0 ≤ Kd P^3*τ g by positivity,
    show 0 ≤ Kd P^2*τ g^2 by positivity,show 0 ≤ Kd P^3*τ g^3 by positivity]

theorem gross_le (hp : Model P) (x : H g) :
    (1+τ g^2)*(4*allowance P x + 48*overlap P) ≤ K₀ P * (1+‖x‖^2) := by
  have ht := τ_pos hp.geometry
  have hd := kd_pos hp
  apply le_trans _ (mul_le_mul_of_nonneg_right (reserve_le hp) (by positivity : 0 ≤ 1+‖x‖^2))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := allowance_le hp x
  have ho := (overlap_le hp).trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (sq_nonneg ‖x‖)))
  unfold reserve
  linarith only [ho,ha,show 0 ≤ Kd P * (1+‖x‖^2) by positivity,
    show 0 ≤ Kd P ^ 2 * (1+‖x‖^2) by positivity,
    show 0 ≤ Kd P ^ 3 * τ g * (1+‖x‖^2) by positivity]

end Bounds

end HeatRigidity
