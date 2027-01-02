module

public import RigidityProof.SignedPencil

/-!
## The length-dependent constant in the full time-line estimate
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Axis

variable {b p : H g} {J : Linearized P b p} {hg : Allowed g} {σ ν C : ℝ} {F X : Modes g}

theorem lower.pencil (h : lower (frame hg J) σ C) (he : Pencil hg J σ ν F X) :
    modeSq X ≤ 2*C^2 * modeSq F := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) (h _ _ _ (pencil_shift he)) 2
  rw [mul_pow] at hu
  rw [mul_assoc]
  exact (signed_sq X).trans (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left (data_sq F) (sq_nonneg _))) (by norm_num))

theorem lower.line (h : lower (frame hg J) σ C) :
    LineEstimate hg J σ (2*C^2) := by
  intro s T x p v q l j hx hp ht h₁ h₂ h₃ h₄
  obtain ⟨hf,hj⟩ := residual_mem hg J σ hx hp ht
  obtain ⟨hi,he⟩ := mode_integral (dt_memLp (hx.primitive.continuous ht) 2)
    (dt_memLp (hp.primitive.continuous ht) 2)
  obtain ⟨hi',he'⟩ := mode_integral hf hj
  rw [← he,← he',← integral_const_mul]
  exact integral_mono hi (hi'.const_mul _) (fun η =>
    h.pencil (time_modes hg J σ (2*Real.pi*η) hx hp ht h₁ h₂ h₃ h₄))

theorem polynomial_line (hp : Model P) :
    ∃ L₀ C : ℝ, 1 ≤ L₀ ∧ 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∀ b, ∀ hb : b ∈ wells P,
      ∃ σ ∈ Icc 0 (((multiplicity P:ℝ)+1)/L), LineEstimate hp.geometry
        (Hamilton.jet hp b hb) σ (C * (L^multiplicity P)^2) := by
  obtain ⟨L₀,K,hL,hK,h⟩ := good_line hp
  refine ⟨L₀,2*K^2,hL,by positivity,fun L hl b hb => ?_⟩
  obtain ⟨σ,hσ,he⟩ := h L hl b hb
  rw [Hamilton.V_eq hp hb] at he
  exact ⟨σ,hσ,by rw [mul_assoc,← mul_pow]; exact he.line⟩

end Axis

end HeatRigidity
