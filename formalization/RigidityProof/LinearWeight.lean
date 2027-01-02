module

public import RigidityProof.Actuation

/-!
## Exponential spatial conjugation for the compact-support argument of Section 4.1
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Carleman

namespace Strip
variable {i j : Fin g.n} {τ : ℝ} {f : Space g → ℝ}

def plane (i : Fin g.n) (τ : ℝ) := Real.exp ∘ (τ • coord i)

theorem plane_smooth (i : Fin g.n) (τ : ℝ) : ContDiff ℝ ∞ (plane i τ) :=
  Real.contDiff_exp.comp ((coord_smooth i).const_smul τ)

theorem plane_partial (i j : Fin g.n) (τ : ℝ) :
    partialAt j (plane i τ) = (if i = j then τ else 0) • plane i τ := by
  ext x
  rw [plane,partial_exp_smul (coord_smooth i),partial_coord]
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  split <;> ring

theorem plane_lap (i : Fin g.n) (τ : ℝ) (x : Space g) :
    HeatSelection.lap (plane i τ) x = τ^2 * plane i τ x := by
  rw [HeatSelection.lap,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [plane_partial,partial_smul (plane_smooth i τ),plane_partial]
    simp [sq,mul_assoc]
  · intro j _ hj
    rw [plane_partial,partial_smul (plane_smooth i τ)]
    simp [Ne.symm hj]
  simp

theorem plane_cross (i : Fin g.n) (τ : ℝ) (x : Space g) :
    cross (plane i τ) f x = τ * plane i τ x * partialAt i f x := by
  rw [cross,Finset.sum_eq_single i]
  · rw [plane_partial]
    simp
  · intro j _ hj
    rw [plane_partial]
    simp [Ne.symm hj]
  simp

theorem conjugate (hf : ContDiff ℝ ∞ f) (i : Fin g.n) (τ : ℝ) :
    plane i τ * HeatSelection.lap f =
      HeatSelection.lap (plane i τ*f) + τ^2 • (plane i τ*f) +
        (-2*τ) • partialAt i (plane i τ*f) := by
  ext x
  rw [Pi.mul_apply,Pi.add_apply,Pi.add_apply,lap_mul (plane_smooth i τ) hf,
    plane_lap,plane_cross,partial_mul (plane_smooth i τ) hf,plane_partial]
  simp only [ite_true,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply]
  ring

theorem gradient_orthogonal (hf : Test (domain g) f) (i : Fin g.n) :
    ⟪field (partialAt i f) (smooth_partial hf.1 i).continuous,field f hf.1.continuous⟫_ℝ = 0 := by
  have hi := (weakD_iff.mp (weakD_smooth hf.1 i)) f hf
  rw [real_inner_comm] at hi
  linarith only [hi]

theorem lap_orthogonal (hf : Test (domain g) f) (i : Fin g.n) :
    ⟪field (partialAt i f) (smooth_partial hf.1 i).continuous,
      field (HeatSelection.lap f) (lap_smooth hf.1).continuous⟫_ℝ = 0 := by
  rw [lap_field hf.1,inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  have he := weakD_iff.mp (weakD_smooth (smooth_partial hf.1 j) j) _ (hf.partial_isTest i)
  have hc : field (partialAt j (partialAt i f))
      (smooth_partial (smooth_partial hf.1 i) j).continuous =
      field (partialAt i (partialAt j f)) (smooth_partial (smooth_partial hf.1 j) i).continuous := by
    congr 1
    exact partial_comm hf.1 j i
  rw [hc,gradient_orthogonal (hf.partial_isTest j) i,neg_zero] at he
  exact he

theorem conjugate_field (hf : ContDiff ℝ ∞ f) (i : Fin g.n) (τ : ℝ) :
    let h := (plane_smooth i τ).mul hf
    times (plane_smooth i τ).continuous (field (HeatSelection.lap f) (lap_smooth hf).continuous) =
      field (HeatSelection.lap (plane i τ*f)) (lap_smooth h).continuous +
      τ^2 • field (plane i τ*f) h.continuous +
      (-2*τ) • field (partialAt i (plane i τ*f)) (smooth_partial h i).continuous := by
  intro h
  rw [times_field,← field_smul,← field_smul,← field_add,← field_add]
  congr 1
  exact conjugate hf i τ

end Strip

end HeatRigidity
