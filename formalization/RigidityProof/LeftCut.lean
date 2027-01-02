module

public import RigidityProof.PastCostate

/-!
## Polynomial left cutoff exploiting backward decay
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K C : ℝ} {x p f h v q l j : Path g} {u : Input g}
  {b r : H g} {J : Linearized P b r} {hg : Allowed g} {hp : Model P}

variable {L R A : ℝ}

def leftCut (n : ℕ) (L t : ℝ) := 1 - (-t)^(n+1)/L^(n+1)
def leftSlope (n : ℕ) (L t : ℝ) := ((n:ℝ)+1)*(-t)^n/L^(n+1)

theorem left_deriv (n : ℕ) (L t : ℝ) :
    HasDerivAt (leftCut n L) (leftSlope n L t) t := by
  convert ((((hasDerivAt_id' t).neg).pow (n+1)).div_const (L^(n+1))).const_sub 1 using 1
  all_goals first | rfl | simp [leftSlope,neg_div]

theorem past_slope (hp : Model P) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L R A t : ℝ} {z : H g}, 0 < L → 0 < R → R ≤ L^(n+1) →
      0 ≤ A → t ≤ 0 → ‖z‖ ≤ Real.exp (-(gap g/2)*(-t))*A →
      ‖leftSlope n L t • z‖ ≤ B*A/R := by
  obtain ⟨D,hD,hd⟩ := exp_to_power (half_pos (gap_pos hp.geometry)) n
  refine ⟨((n:ℝ)+1)*D,by positivity,?_⟩
  intro L R A t z hl hr hi ha ht hz
  have hh := neg_nonneg.mpr ht
  have hu := hd (-t+1) (-t) (by positivity) le_rfl
  have hv := pow_le_pow_left₀ hh (le_add_of_nonneg_right zero_le_one) n
  have he : (-t)^n * ‖z‖ ≤ D*A := by
    refine (mul_le_mul hv (hz.trans (mul_le_mul_of_nonneg_right hu ha))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [norm_smul,Real.norm_of_nonneg (by unfold leftSlope; positivity : 0 ≤ leftSlope n L t)]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hr hi :
    ((n:ℝ)+1)*D*A/L^(n+1) ≤ _)
  rw [leftSlope,div_mul_eq_mul_div,mul_assoc,mul_assoc _ D]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

theorem negative_cut (hp : Model P) (n : ℕ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L R : ℝ} {p q j : Path g} {b r : H g}
      (J : Linearized P b r), b ∈ wells P → 0 < L → L ≤ R → R ≤ L^(n+1) →
      Derivatives 0 R p q j → ‖p 0‖ ≤ A →
      ∃ z u f h, Piece hp.geometry J (-L) 0 0 z u f h ∧
        Small hp.geometry (-L) 0 (B/R) 0 z u f h ∧ z (-L) = 0 ∧ z 0 = p 0 := by
  obtain ⟨B,hB,h⟩ := past_slope hp n
  refine ⟨(B*A)^2,sq_nonneg _,?_⟩
  intro L R p q j b r J hb hL hR hR' hd ha
  obtain ⟨y,hy,hv,he⟩ := past_piece hp J hb hd hL.le hR
  have hx := hv.mul (show Continuous (leftSlope n L) by unfold leftSlope; fun_prop) (left_deriv n L)
  have h₀ : mult (leftCut n L) (0 : Path g) = 0 := by ext; simp [mult]
  rw [h₀] at hx
  refine ⟨_,_,_,_,hx,?_,?_,?_⟩
  · refine ⟨fun _ => (B*A)^2/R^2,integrable_const _,?_,?_⟩
    · rw [integral_const,dt_univ (neg_nonpos.mpr hL.le),zero_sub,neg_neg,smul_eq_mul]
      have hr := hL.trans_le hR
      exact (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ (B*A)^2/R^2)).trans_eq (by field_simp)
    filter_upwards [dt_ae_closed (-L) 0] with t ht
    have hu := h hL (hL.trans_le hR) hR' hA ht.2
      ((he t ht).trans (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le))
    have hw := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [div_pow] at hw
    simpa [pairSq,work,mult] using And.intro hw (show 0 ≤ (B*A)^2/R^2 by positivity)
  · simp [mult,leftCut,hL.ne']
  simp [mult,leftCut,hy]

end Variation

end HeatRigidity
