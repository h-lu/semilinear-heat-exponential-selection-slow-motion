module

public import RigidityProof.CausalWindow

/-!
## Normalizing the adjusted difference on a prescribed horizon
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

theorem small_remainder (hp : Model P) (hS : 0 ≤ S) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {X Y : ℝ → E g} {G u : Path g} {b : H g} {d : ℝ},
      Driven hp S R X G → Driven hp S R Y 0 → b ∈ wells P →
      LinearHeat R ((X 0).1-(Y 0).1) 0 u →
      0 < d → d ≤ δ → closeOn P b R d X → closeOn P b R d Y →
      ‖(X 0).1-(Y 0).1‖ ≤ δ*d → (∫ t, ‖G t‖^2 ∂dt 0 R) ≤ δ*d^2 →
      (∫ t, sqPair (remainder hp b X Y u G t) ∂dt 0 R) ≤ 2*3^2/R^3*d^2 := by
  let α := 1/R^3
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨K,hK,hk⟩ := uniform_V hp
  obtain ⟨η,hη,he⟩ := taylor_mass hp hS hR hα
  let σ := Real.sqrt (α/(R*(2*K^2)))
  have hσ : 0 < σ := by unfold σ; positivity
  let δ := min (min 1 η) (min α σ)
  have hd : 0 < δ := lt_min (lt_min one_pos hη) (lt_min hα hσ)
  have hdη : δ ≤ η := (min_le_left ..).trans (min_le_right ..)
  have hdα : δ ≤ α := (min_le_right ..).trans (min_le_left ..)
  have hdσ : δ ≤ σ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hd,(min_le_left ..).trans (min_le_left ..),?_⟩
  intro X Y G u b d hx hy hb hu h h' hi hj h₀ h₁
  refine (remainder_integral hx hy hu (hk _ hb)).trans ?_
  have h₂ := he hx hb (h'.trans hdη) hi
  have h₃ := he hy hb (h'.trans hdη) hj
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_right hdα (sq_nonneg d))
  have h₅ : R*(2*(K*‖(X 0).1-(Y 0).1‖)^2) ≤ α*d^2 := by
    have hv := h₀.trans (mul_le_mul_of_nonneg_right hdσ h.le)
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (by positivity : 0 ≤ R*(2*K^2))
    rw [mul_pow σ,show σ^2 = α/(R*(2*K^2)) from Real.sq_sqrt (by positivity),
      ← mul_assoc (R*(2*K^2)),mul_div_cancel₀ _ (by positivity)] at hi
    linarith only [hi]
  rw [show 2*(3:ℝ)^2/R^3*d^2 = 18*(α*d^2) by unfold α;ring]
  linarith only [h₂,h₃,h₄,h₅,mul_nonneg hα.le (sq_nonneg d)]

theorem adjusted_bound (hg : Allowed g)
    (hu : LinearHeat R ((X 0).1-(Y 0).1) 0 u)
    (hi : closeOn P b R d X) (hj : closeOn P b R d Y)
    (h₀ : ‖(X 0).1-(Y 0).1‖ ≤ d) (ht : t ∈ Icc 0 R) :
    ‖adjusted X Y u t‖ ≤ 3*d := by
  have hv : ‖(u t,(0:H g))‖ ≤ d := max_le ((free_bound hg hu ht).trans h₀)
    (by rw [norm_zero]; exact (norm_nonneg _).trans h₀)
  have hw := norm_sub_le (X t-label P b) (Y t-label P b)
  rw [sub_sub_sub_cancel_right] at hw
  exact (norm_sub_le ..).trans ((add_le_add (hw.trans (add_le_add (hi _ ht) (hj _ ht))) hv).trans_eq
    (by ring))

end Hamilton

end HeatRigidity
