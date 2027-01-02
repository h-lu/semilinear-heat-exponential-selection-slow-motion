module

public import RigidityProof.ShiftSums

/-!
## Simultaneous normalization for all subsets of a separated family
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

theorem normalize (hL : 0 < L) (hs : ∀ i j, i ≠ j → 1/L ≤ ‖s i-s j‖)
    (hx : ∀ i, ‖X i‖ = 1) (ha : ∃ i, a i ≠ 0) (he : F (∑ i, a i • X i) = 0) :
    ∃ c : Fin (n+1) → ℂ, F (combineAt s c X ∅) = 0 ∧ (∀ i, ‖c i‖ ≤ L^n) ∧
      (∀ J, ‖combineAt s c X J‖ ≤ 1) ∧ ∃ J, ‖combineAt s c X J‖ = 1 := by
  obtain ⟨A,_,hA⟩ := univ.exists_max_image (fun J => ‖combineAt s a X J‖) univ_nonempty
  let d := ‖combineAt s a X A‖
  have hv (i) : ‖a i‖ ≤ L^n * d := (separation hL hs hx a i).trans
    (mul_le_mul_of_nonneg_left (hA _ (mem_univ _)) (by positivity))
  obtain ⟨i,hi⟩ := ha
  have hd : 0 < d := pos_of_mul_pos_right ((norm_pos_iff.mpr hi).trans_le (hv i)) (by positivity)
  let c := fun j => (d:ℂ)⁻¹ * a j
  have hc (J) : combineAt s c X J = (d:ℂ)⁻¹ • combineAt s a X J := by
    simp only [combineAt,weight,c,Finset.smul_sum,smul_smul,mul_assoc]
  have hn : ‖(d:ℂ)⁻¹‖ = d⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hd.le]
  refine ⟨c,?_,fun j => ?_,fun J => ?_,A,?_⟩
  · rw [hc,map_smul]
    simp only [combineAt,weight,Finset.prod_empty,mul_one,he,smul_zero]
  · unfold c
    rw [norm_mul,hn,inv_mul_le_iff₀ hd,mul_comm d]
    exact hv j
  · rw [hc,norm_smul,hn,inv_mul_le_iff₀ hd,mul_one]
    exact hA J (mem_univ J)
  rw [hc,norm_smul,hn]
  exact inv_mul_cancel₀ hd.ne'

def errorConstant (n : ℕ) (K : ℝ) := ((n:ℝ)+1)*(2*K)^(n+1)

theorem error_bound (hL : 0 < L) (_hε : 0 ≤ ε) (hK : 1 ≤ K) (hs : ∀ i, ‖s i‖ ≤ K)
    (ha : ∀ i, ‖a i‖ ≤ L^n) (hy : ∀ i, ‖Y i‖ ≤ ε/L^n)
    (J : Finset (Fin (n+1))) :
    ‖combineAt s a Y J‖ ≤ errorConstant n K * ε := by
  have hK' := zero_lt_one.trans_le hK
  unfold combineAt
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (2*K)^(n+1)*ε) ?_).trans_eq ?_)
  · intro i _
    rw [norm_smul]
    apply (mul_le_mul ((weight_bound hK hs a J i).trans (mul_le_mul_of_nonneg_right
      (ha i) (by positivity))) (hy i) (norm_nonneg _) (by positivity)).trans_eq
    field_simp
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    errorConstant,mul_assoc]

theorem normalized_system (hg : Allowed g)
    (hL : 0 < L) (hε : 0 ≤ ε) (hK : 1 ≤ K) (hs : ∀ i, ‖s i‖ ≤ K)
    (hd : ∀ i j, i ≠ j → 1/L ≤ ‖s i-s j‖)
    (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ ≤ ε/L^n)
    (h : ∀ i, Shifted U (s i) (X i) (Y i)) (ha : ∃ i, a i ≠ 0) (he : F (∑ i, a i • X i) = 0) :
    ∃ Z W : Finset (Fin (n+1)) → CPair g, F (Z ∅) = 0 ∧ Z univ = 0 ∧
      (∀ J, ‖Z J‖ ≤ 1) ∧ (∃ J, ‖Z J‖ = 1) ∧ (∀ J, ‖W J‖ ≤ errorConstant n K * ε) ∧
      ∀ J j, j ∉ J → Shifted U (s j) (Z J) (Z (insert j J) + W J) := by
  obtain ⟨c,hc,hb,hn,hm⟩ := normalize hL hd hx ha he
  exact ⟨_,_,hc,combine_full,hn,hm,error_bound hL hε hK hs hb hy,
    fun _ _ hj => combine_step hg h c hj⟩

end Axis

end HeatRigidity
