module

public import RigidityProof.ShiftNormalization

/-!
## Compactness and rigidity for the normalized triangular system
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

theorem triangular_zero {Z : Finset (Fin (n+1)) → CPair g} {ν : Fin (n+1) → ℝ}
    (hg : Allowed g) (hf : ∀ x ∈ roots U, F x = x) (he : F (Z ∅) = 0)
    (hz : Z univ = 0)
    (h : ∀ J j, j ∉ J → Shifted U (point (ν j)) (Z J) (Z (insert j J))) : Z = 0 := by
  have hm (J : Finset (Fin (n+1))) : Z J ∈ roots U := by
    refine Finset.strongDownwardInductionOn (p := fun J => Z J ∈ roots U)
      J ?_ J.card_le_univ
    intro J ih _
    by_cases hj : J = Finset.univ
    · rw [hj,hz]; exact (roots U).zero_mem
    rw [Finset.eq_univ_iff_forall] at hj
    push Not at hj
    obtain ⟨j,hj⟩ := hj
    exact roots_preimage hg (h J j hj) (ih (card_le_univ _) (ssubset_insert hj))
  have h₀ := (hf _ (hm ∅)).symm.trans he
  funext J
  change Z J = 0
  induction J using Finset.induction_on with
  | empty => exact h₀
  | @insert j J hj ih =>
    have hh := h J j hj
    rw [ih] at hh
    exact shifted_unique hh (shifted_zero hg _ _)

theorem shifted_limit {V : ℕ → Mat g} {s : ℕ → ℂ} {X Y : ℕ → CPair g}
    {U : Mat g} {t : ℂ} {x y : CPair g} (hg : Allowed g)
    (hv : Tendsto V atTop (𝓝 U)) (hs : Tendsto s atTop (𝓝 t))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (he : ∀ i, Shifted (V i) (s i) (X i) (Y i)) : Shifted U t x y := by
  have hh : Continuous (fun a : Mat g × CPair g => cx a.1 a.2) := by
    change Continuous (fun a : Mat g × CPair g =>
      pack (a.1 (realPart a.2)) (a.1 (imagPart a.2)))
    unfold pack combine
    fun_prop
  have hu := hh.continuousAt.tendsto.comp (hv.prodMk_nhds hx)
  rw [shifted_iff hg,sub_apply,smul_apply,one_apply_eq_self]
  refine tendsto_nhds_unique hx
    (((cx (G hg)).continuous.continuousAt.tendsto.comp (hy.sub (hu.sub (hs.smul hx)))).congr' ?_)
  filter_upwards with i
  have hi := (shifted_iff hg).mp (he i)
  rw [sub_apply,smul_apply,one_apply_eq_self] at hi
  exact hi.symm

theorem shift_set (hg : Allowed g) (hK : 0 ≤ K) (R : ℝ) :
    ∃ A : Set (CPair g), IsCompact A ∧ 0 ∈ A ∧
      ∀ {U : Mat g} {s : ℂ} {x y : CPair g}, (∀ z, ‖cx U z‖ ≤ K*‖z‖) →
        ‖s‖ ≤ K → ‖x‖ ≤ 1 → ‖y‖ ≤ R → Shifted U s x y → x ∈ A := by
  obtain ⟨A,hA,ha⟩ := (cx_compact_of (compact hg)).image_closedBall_subset_compact (R+2*K)
  refine ⟨insert 0 A,hA.insert _,Set.mem_insert _ _,?_⟩
  intro U s x y hu hs hx hy h
  refine Set.mem_insert_of_mem _ (ha ⟨_,mem_closedBall_zero_iff.mpr ?_,((shifted_iff hg).mp h).symm⟩)
  rw [sub_apply,smul_apply,one_apply_eq_self]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hy (norm_sub_le _ _)).trans
  rw [norm_smul]
  linarith only [hu x,mul_le_of_le_one_right hK hx,
    mul_le_mul_of_nonneg_right hs (norm_nonneg x)]

end Axis

end HeatRigidity
