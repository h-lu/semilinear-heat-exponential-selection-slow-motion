module

public import RigidityProof.MemoryPrimitive

/-!
## Fitting the cut and total costs inside the prescribed coefficient
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {W ψ : H g → ℝ} {b x : H g} {s t T A D G X : ℝ} {y : Path g} {u : Input g}

theorem scaled_le (hk : 8 ≤ k) (h : 1/(k:ℝ)*D ≤ G+X) :
    D ≤ (k:ℝ)*G + k*X := by
  rw [one_div,inv_mul_le_iff₀ (positive_index hk),mul_add] at h
  exact h

theorem coeff_bound (hp : Model P) (hk : 8 ≤ k) :
    (k:ℝ)*(k+L P) ≤ mass P k ∧ (k:ℝ)*((2*k+L P+1)*L P^2) ≤ mass P k := by
  have h₁ := index_one hk
  have h₂ := L_one hp
  have h₃ := positive_index hk
  have h₄ := L_pos hp
  have hh : (k:ℝ) + L P ≤ k * (1+L P) := by nlinarith only [h₁,h₄]
  have hh' : 2*(k:ℝ)+L P+1 ≤ k*(3+L P) := by nlinarith only [h₁,h₄]
  have ha : 1+L P ≤ B P := by
    unfold B
    linarith only [h₄,sq_nonneg (L P),show 0 ≤ L P^3 by positivity]
  have hb : (3+L P)*L P^2 ≤ B P := by
    unfold B
    linarith only [h₄,sq_nonneg (L P),show 0 ≤ L P^3 by positivity]
  unfold mass
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh h₃.le,mul_le_mul_of_nonneg_right ha
      (sq_nonneg (k:ℝ))]
  · linarith only [mul_le_mul_of_nonneg_left hh'
      (show 0 ≤ (k:ℝ)*L P^2 by positivity),mul_le_mul_of_nonneg_right hb (sq_nonneg (k:ℝ))]

def Anchor (P : Problem g) (ψ : H g → ℝ) (y : Path g) (u : Input g)
    (s : ℝ) (b : H g) (A : ℝ) :=
  A - charge ψ b (steadyPrice P b) (y s) - L P * ‖y s-b‖^2 ≤ action P u y 0 s - m P*s

theorem steady_anchor (hy : Heat P T x u y) (ψ : H g → ℝ) :
    Anchor P ψ y u 0 x (ψ x) := by
  simp [Anchor,charge,hy.2.2.2.1,action,dt_same]

theorem value_anchor (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hy : Heat P T x u y) (hs : s ∈ Icc 0 T) (hc : inCap P (y s)) (hb : b ∈ wells P) :
    Anchor P W y u s b (W x) := by
  have hi := hw.domination hp (hy.restrict hp.geometry hs.1 hs.2)
  rw [excess,hm] at hi
  unfold Anchor
  change _ ≤ cost P s u y - m P*s
  linarith only [hi,upper_jet hp hm hw hb hc]

theorem charge_bound (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hψ : ∀ c ∈ wells P, ψ c ≤ W c) (hb : b ∈ wells P) (hx : inCap P x) :
    charge ψ b (steadyPrice P b) x ≤ L P^2 := by
  have h₁ := (well_norms hp hb).1.trans (L_budget hp).2.1
  have h₂ := cap_distance hp hx hb
  rw [charge,sq]
  exact (add_le_of_nonpos_left ((hψ b hb).trans (well_price_nonpos hp hm hw hb))).trans
    ((real_inner_le_norm _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (L_pos hp).le))

theorem depth_total (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (ho : Optimal P T x u y) (hs : s ∈ Icc 0 T)
    (hy : Capped P u y s T) (hb : b ∈ wells P) (ha : Anchor P ψ y u s b A) :
    dissipation P y u s T ≤ (k:ℝ)*(excessValue P x T-A) + mass P k := by
  have hh := extended_comparison hp hk hc ho.1 hs.1 hs.2 le_rfl hy hb hb
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (cap_distance hp
    (hy.1 _ (left_mem_Icc.mpr hs.2)) hb) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (cap_distance hp
    (hy.1 _ (right_mem_Icc.mpr hs.2)) hb) 2
  have h₃ := charge_bound hp hm hw hψ hb (hy.1 _ (right_mem_Icc.mpr hs.2))
  have h₄ := ho.1.action_add hp le_rfl hs.1 hs.2 le_rfl
  rw [show action P u y 0 T = cost P T u y from rfl,ho.cost_eq] at h₄
  refine le_trans ?_ (add_le_add le_rfl (coeff_bound hp hk).2)
  apply scaled_le hk
  unfold account at hh
  unfold Anchor at ha
  unfold excessValue
  linarith only [hh,ha,h₃,h₄,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (positive_index hk).le,
    mul_le_mul_of_nonneg_left h₁ (L_pos hp).le]

end HeatRigidity
