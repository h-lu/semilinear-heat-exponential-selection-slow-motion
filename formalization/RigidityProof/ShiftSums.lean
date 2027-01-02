module

public import RigidityProof.RootProjection

/-!
## Polynomial combinations of approximate eigenvectors on separated lines
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral
open Finset

namespace Axis

variable {n : ℕ} {K ε L : ℝ} {U : Mat g} {s a : Fin (n+1) → ℂ}
    {X Y : Fin (n+1) → CPair g} {F : CMat g}

def weight (s a : Fin (n+1) → ℂ) (J : Finset (Fin (n+1))) (i : Fin (n+1)) : ℂ :=
  a i * ∏ j ∈ J, (s i-s j)

def combineAt (s a : Fin (n+1) → ℂ) (X : Fin (n+1) → CPair g) (J : Finset (Fin (n+1))) :=
  ∑ i, weight s a J i • X i

theorem weight_zero {J : Finset (Fin (n+1))} {i : Fin (n+1)} (hi : i ∈ J) :
    weight s a J i = 0 := by
  unfold weight
  rw [Finset.prod_eq_zero hi (sub_self _),mul_zero]

theorem combine_full : combineAt s a X univ = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [weight_zero (mem_univ _),zero_smul]

theorem combine_step (hg : Allowed g) (h : ∀ i, Shifted U (s i) (X i) (Y i))
    (a : Fin (n+1) → ℂ) {J : Finset (Fin (n+1))} {j : Fin (n+1)} (hj : j ∉ J) :
    Shifted U (s j) (combineAt s a X J) (combineAt s a X (insert j J)+combineAt s a Y J) := by
  have he (i) : Shifted U (s j) (X i) (Y i + (s i-s j) • X i) := shift_change (h i)
  have h' := shifted_sum (a := weight s a J) hg univ (fun i _ => he i)
  refine Eq.mpr (congrArg (Shifted U (s j) (combineAt s a X J)) ?_) h'
  simp only [smul_add,sum_add_distrib]
  rw [add_comm _ (combineAt s a Y J)]
  congr 1
  unfold combineAt
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,weight,weight,prod_insert hj,mul_comm (s i-s j),mul_assoc]

theorem combine_single (i : Fin (n+1)) :
    combineAt s a X (univ.erase i) = weight s a (univ.erase i) i • X i := by
  unfold combineAt
  rw [sum_eq_single i]
  · intro j _ hj
    rw [weight_zero (mem_erase.mpr ⟨hj,mem_univ _⟩),zero_smul]
  simp

theorem separation (hL : 0 < L) (hs : ∀ i j, i ≠ j → 1/L ≤ ‖s i-s j‖)
    (hx : ∀ i, ‖X i‖ = 1) (a : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ‖a i‖ ≤ L^n * ‖combineAt s a X (univ.erase i)‖ := by
  have hh := Finset.prod_le_prod₀ (s := univ.erase i) (f := fun _ => 1/L)
    (fun _ _ => by positivity) (fun j hj => hs i j (mem_erase.mp hj).1.symm)
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.add_sub_cancel,
    one_div,inv_pow] at hh
  rw [combine_single,norm_smul,hx,mul_one,weight,norm_mul,norm_prod]
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg (a i)))
    (pow_pos hL n).le
  exact le_trans (by field_simp; exact le_rfl : ‖a i‖ ≤ L^n*(‖a i‖*(L^n)⁻¹)) hv

theorem weight_bound (hK : 1 ≤ K) (hs : ∀ i, ‖s i‖ ≤ K)
    (a : Fin (n+1) → ℂ) (J : Finset (Fin (n+1))) (i : Fin (n+1)) :
    ‖weight s a J i‖ ≤ ‖a i‖ * (2*K)^(n+1) := by
  rw [weight,norm_mul,norm_prod]
  have hh := Finset.prod_le_prod₀ (s := J) (f := fun j => ‖s i-s j‖) (g := fun _ => 2*K)
    (fun _ _ => norm_nonneg _) (fun j _ =>
      (norm_sub_le _ _).trans (by linarith only [hs i,hs j]))
  rw [prod_const] at hh
  exact mul_le_mul_of_nonneg_left (hh.trans
    (pow_le_pow_right₀ (by linarith) (by simpa using card_le_univ J))) (norm_nonneg _)

end Axis

end HeatRigidity
