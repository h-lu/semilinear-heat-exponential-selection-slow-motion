module

public import RigidityProof.DataBudget

/-!
## Explicit optimizer bounds and a uniform restart before the prescribed delay
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds
variable {s t T R : ℝ} {x : H g} {y : Path g} {u : Input g}

theorem uniform_norm (hp : Model P) (ho : Optimal P T x u y) (ht : t ∈ Icc 0 T) :
    ‖y t‖^2 ≤ K₀ P * (1+‖x‖^2) := by
  have hi := margin_state hp ho.1 _ ht
  have hh := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [Real.sq_sqrt (margin_pos hp ho.1).le] at hh
  apply hh.trans
  exact (margin_bound hp ho).trans ((le_mul_of_one_le_left
    (add_nonneg (mul_nonneg (by norm_num) (allowance_nonneg P x))
      (mul_nonneg (by norm_num) (overlap_nonneg hp))) (le_add_of_nonneg_right
        (sq_nonneg (τ g)))).trans (gross_le hp x))

theorem state_bound (hp : Model P) (ho : Optimal P T x u y)
    (hx : ‖x‖ ≤ max 1 (vΩ g) * R) : StateBound y T (Y P R) := by
  intro t ht
  apply Real.le_sqrt_of_sq_le
  refine (uniform_norm hp ho ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ?_ _) (K₀_pos hp).le)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem state_bound_initial (hp : Model P) (ho : Optimal P T x u y)
    (hx : BoundedBy x R) (hR : 0 ≤ R) : StateBound y T (Y P R) :=
  state_bound hp ho ((state_norm hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR))

theorem entry_input (hp : Model P) (ho : Optimal P T x u y)
    (hx : BoundedBy x R) (hR : 0 ≤ R) :
    ∀ᵐ t ∂dt 0 T, ‖u t‖ ≤ U₀ P R :=
  optimal_input hp ho hx hR (left_mem_Icc.mpr ho.1.1) (state_bound_initial hp ho hx hR)

theorem prefix_energy (hp : Model P) (ho : Optimal P T x u y) (hs : 1+‖x‖^2 ≤ s) (ht : s ≤ T) :
    (∫ r, ‖y r‖^2 ∂dt 0 s) ≤ s*(2*K₀ P) := by
  have h := τ_pos hp.geometry
  have ha : 0 ≤ s := le_trans (by positivity) hs
  have he := local_energy hp ho.1 le_rfl ha ht
  rw [ho.1.2.2.2.1] at he
  have hi : (∫ r, ‖y r‖^2 ∂dt 0 s) ≤ τ g * (‖x‖^2 + 2 * τ g * action P u y 0 s) := by
    have hh := (le_add_of_nonneg_left (sq_nonneg ‖y s‖)).trans he
    rw [τ,one_div,inv_mul_eq_div]
    rw [τ,one_div] at hh
    exact (le_div_iff₀' (firstRate_pos hp.geometry)).mpr hh
  apply hi.trans
  have hi' := action_enlarged hp ho le_rfl ha ht
  rw [sub_zero] at hi'
  have hw := margin_bound hp ho
  let B := 4*allowance P x + 48*overlap P
  have hl : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) (allowance_nonneg _ _))
    (mul_nonneg (by norm_num) (overlap_nonneg hp))
  have hm : 2*τ g*action P u y 0 s ≤ P.β*τ g*s*Z₀ P^2 + B := by
    unfold B
    linarith only [hi',hw,allowance_nonneg P x,overlap_nonneg hp]
  have hb : τ g * B ≤ K₀ P*s := by
    have hh : τ g ≤ 1 + τ g^2 := by linarith only [sq_nonneg (τ g-1),h]
    exact (mul_le_mul_of_nonneg_right hh hl).trans
      ((gross_le hp x).trans (mul_le_mul_of_nonneg_left hs (K₀_pos hp).le))
  have hw' := mul_le_mul_of_nonneg_right (k_load hp) ha
  linarith only [mul_le_mul_of_nonneg_left hm h.le,hb,hw',
    mul_le_mul_of_nonneg_left (show ‖x‖^2 ≤ s by linarith only [hs]) h.le]

theorem delay_eq (g : Geometry) (R : ℝ) : delay g R = 2 + (vΩ g * R)^2 := by
  unfold delay vΩ
  rw [mul_pow,Real.sq_sqrt (by positivity)]

theorem delay_two (g : Geometry) (R : ℝ) : 2 ≤ delay g R := by
  rw [delay_eq]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem restart (hp : Model P) (ho : Optimal P T x u y) (hx : BoundedBy x R)
    (ht : delay g R ≤ T) : ∃ s ∈ Icc 0 (delay g R-1), ‖y s‖ ≤ r P := by
  have hk := K₀_pos hp
  have hs : 1+‖x‖^2 ≤ delay g R-1 := by
    rw [delay_eq]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (state_norm hx) 2]
  have ht' := (sub_le_self _ zero_le_one).trans ht
  have he := prefix_energy hp ho hs ht'
  have hpos : 0 < delay g R-1 := by linarith only [delay_two g R]
  obtain ⟨s,ha,hb⟩ := ho.1.small_phase le_rfl hpos ht'
    (Real.sqrt_nonneg (2*K₀ P)) (by rw [sub_zero,Real.sq_sqrt (by positivity)];exact he)
  exact ⟨s,ha,hb.trans (le_add_of_nonneg_left (steadySizes_nonneg hp))⟩

end Bounds

end HeatRigidity
