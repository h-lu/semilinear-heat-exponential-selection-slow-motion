module

public import RigidityProof.TriangularLimit

/-!
## Equally spaced real shifts and unit approximate eigenvectors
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

def shiftAt (L : ℝ) (i : Fin (n+1)) := ((i.val : ℝ)+1)/L

theorem shiftAt_mem (hL : 0 < L) (i : Fin (n+1)) :
    shiftAt L i ∈ Icc 0 (((n:ℝ)+1)/L) := by
  unfold shiftAt
  exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) hL.le⟩

def nodes (L : ℝ) (ν : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℂ :=
  (shiftAt L i : ℂ)+point (ν i)

theorem nodes_dist (hL : 0 < L) (ν : Fin (n+1) → ℝ)
    (i j : Fin (n+1)) (hi : i ≠ j) : 1/L ≤ ‖nodes L ν i-nodes L ν j‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [nodes,Complex.sub_re,Complex.add_re,Complex.ofReal_re,point,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,shiftAt,
    ← sub_div,abs_div,abs_of_pos hL,add_sub_add_right_eq_sub]
  apply div_le_div_of_nonneg_right _ hL.le
  rw [le_abs]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hi (Fin.ext h)) with hh|hh
  · right; rw [neg_sub,le_sub_iff_add_le,add_comm]
    exact_mod_cast hh
  left; rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast hh

def lower (U : Mat g) (σ C : ℝ) := ∀ (ν : ℝ) (x y : CPair g),
  Shifted U ((σ:ℂ)+point ν) x y → ‖x‖ ≤ C*‖y‖

theorem fail_unit {σ : ℝ} (hg : Allowed g) (n : ℕ) (hL : 0 < L) (hε : 0 < ε)
    (h : ¬lower U σ (ε⁻¹*L^n)) :
    ∃ (ν : ℝ) (x y : CPair g), Shifted U ((σ:ℂ)+point ν) x y ∧ ‖x‖ = 1 ∧ ‖y‖ ≤ ε/L^n := by
  unfold lower at h
  push Not at h
  obtain ⟨ν,x,y,hs,hh⟩ := h
  have hx := lt_of_le_of_lt (by positivity : 0 ≤ ε⁻¹*L^n*‖y‖) hh
  have he := shifted_smul hg hs (↑‖x‖ : ℂ)⁻¹
  have hn : ‖(↑‖x‖ : ℂ)⁻¹‖ = ‖x‖⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hx.le]
  refine ⟨ν,_,_,he,by rw [norm_smul,hn,inv_mul_cancel₀ hx.ne'],?_⟩
  rw [norm_smul,hn,inv_mul_le_iff₀ hx,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_assoc,inv_mul_lt_iff₀ hε] at hh
  linarith only [hh]

theorem nodes_bound {ν : Fin (n+1) → ℝ} (hL : (n:ℝ)+1 ≤ L)
    (hU : ∀ x, ‖cx U x‖ ≤ K*‖x‖) (hx : ∀ i, ‖X i‖ = 1)
    (hy : ∀ i, ‖Y i‖ ≤ 1) (he : ∀ i, Shifted U (nodes L ν i) (X i) (Y i))
    (i : Fin (n+1)) : |ν i| ≤ K+2 ∧ ‖nodes L ν i‖ ≤ K+3 := by
  have hh : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hs := shiftAt_mem hh i
  have ht := hs.2.trans ((div_le_one hh).mpr hL)
  have hv := bound hU (shift_change (t := point (ν i)) (he i))
  rw [hx,mul_one,nodes,add_sub_cancel_right] at hv
  have hu := (norm_add_le (Y i) ((shiftAt L i : ℂ) • X i))
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.1,hx,mul_one] at hu
  have h₁ : |ν i| ≤ K+2 := by linarith only [hu,hy i,ht,hv]
  refine ⟨h₁,(norm_add_le _ _).trans ?_⟩
  rw [norm_point,Complex.norm_real,Real.norm_of_nonneg hs.1]
  linarith only [ht,h₁]

end Axis

end HeatRigidity
