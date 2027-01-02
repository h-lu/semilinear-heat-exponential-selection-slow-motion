module

public import RigidityProof.DrivenSmall

/-!
## Early tracking with a small time L² forcing and small relative initial error
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Axis

namespace Hamilton

variable {W : H g → ℝ} {A B S R L a d K s t : ℝ} {x y b c : H g} {hp : Model P}
  {X Y Z : ℝ → E g}

variable {G F u v p q f r : Path g} {δ μ ε τ : ℝ}

theorem driven_window (hp : Model P) (hm : rho P = m P) (hS : 0 ≤ S)
    (L : ℝ) (hε : 0 < ε) :
    ∃ R δ : ℝ, L ≤ R ∧ 1 ≤ R ∧ 0 < δ ∧
      ∀ {X Y : ℝ → E g} {G : Path g} {b : H g} {d : ℝ},
      Driven hp S R X G → Driven hp S R Y 0 → b ∈ wells P →
      0 < d → d ≤ δ → closeOn P b R d X → closeOn P b R d Y →
      ‖(X 0).1-(Y 0).1‖ ≤ δ*d → (∫ t, ‖G t‖^2 ∂dt 0 R) ≤ δ*d^2 →
      ∀ t ∈ Icc 0 L, ‖(X t).1-(Y t).1‖ ≤ ε*d := by
  obtain ⟨R,hL,hR,hr⟩ := Variation.causal_window hp hm (by norm_num : (0:ℝ) ≤ 3) L (half_pos hε)
  obtain ⟨δ,hδ,hδ',he⟩ := small_remainder hp hS (zero_lt_one.trans_le hR)
  refine ⟨R,min δ (ε/2),hL,hR,lt_min hδ (half_pos hε),?_⟩
  intro X Y G b d hx hy hb hd hd' hi hj h₀ h₁ t ht
  obtain ⟨u,hu⟩ := free_exists hp.geometry (zero_le_one.trans hR) ((X 0).1-(Y 0).1)
  have h₂ := h₀.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hd.le)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg d))
  have hv := he hx hy hb hu hd (hd'.trans (min_le_left ..)) hi hj h₂ h₃
  have hn : firstPart (adjusted X Y u) 0 = 0 := by
    simp only [firstPart,adjusted,Prod.fst_sub,hu.initial,sub_self]
  have hw := (difference_piece hx hy hu hb).normalize hd hn (fun s hs => by
    rw [Pi.neg_apply,norm_neg]
    exact max_le_iff.mp (adjusted_bound hp.geometry hu hi hj
      (h₂.trans (mul_le_of_le_one_left hd.le hδ')) hs)) hv
  have ht' := hr hb hw _ ht
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd] at ht'
  have ht₀ := (free_bound hp.geometry hu (Icc_subset_Icc_right hL ht)).trans
    (h₀.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hd.le))
  change ‖(X t).1-(Y t).1-u t‖ ≤ _ at ht'
  have ha := norm_add_le ((X t).1-(Y t).1-u t) (u t)
  rw [sub_add_cancel] at ha
  linarith only [ha,ht',ht₀]

end Hamilton

end HeatRigidity
