module

public import RigidityProof.FirstRate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.DSlope

/-!
## Gaussian test functions and a wall correction with nonnegative Laplacian
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Gaussian
variable {z : Space g} {a k : ℝ} {f q : Space g → ℝ}

def sqShift (z : Space g) (x : Space g) := ‖x-z‖ ^ 2

theorem sqShift_smooth (z : Space g) : ContDiff ℝ ∞ (sqShift z) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

theorem partial_sqShift (z : Space g) (i : Fin g.n) :
    partialAt i (sqShift z) = (2:ℝ) • (coord i - fun _ => z i) := by
  funext x
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
  have hd := ((contDiff_id.norm_sq ℝ : ContDiff ℝ ∞ (fun v : Space g => ‖v‖^2)).differentiable
    (by simp) (x-z)).hasFDerivAt.comp x h
  simp only [id_eq,fderiv_norm_sq_apply] at hd
  unfold partialAt
  rw [show fderiv ℝ (sqShift z) x = _ from hd.fderiv]
  simp [innerSL_apply_apply,EuclideanSpace.inner_single_right,coord,two_smul,two_mul]

theorem partial_exp (hf : ContDiff ℝ ∞ f) (i : Fin g.n) :
    partialAt i (Real.exp ∘ f) = (Real.exp ∘ f) * partialAt i f := by
  funext x
  rw [partial_chain hf Real.differentiable_exp,Real.deriv_exp]
  rfl

theorem second_exp (hf : ContDiff ℝ ∞ f) (i : Fin g.n) (x : Space g) :
    partialAt i (partialAt i (Real.exp ∘ f)) x =
      Real.exp (f x) * (partialAt i (partialAt i f) x + (partialAt i f x)^2) := by
  rw [partial_exp hf,partial_mul (show ContDiff ℝ ∞ (Real.exp ∘ f) from hf.exp)
    (smooth_partial hf _),partial_exp hf]
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply]
  ring

def tilt (z : Space g) (a k : ℝ) := (-a) • sqShift z - k • wall g

theorem tilt_smooth (z : Space g) (a k : ℝ) : ContDiff ℝ ∞ (tilt z a k) :=
  (contDiff_const.smul (sqShift_smooth z)).sub (contDiff_const.smul (wall_smooth g))

theorem tilt_second (z : Space g) (a k : ℝ) (i : Fin g.n) (x : Space g) :
    partialAt i (partialAt i (tilt z a k)) x = 2*(k-a) := by
  have h := sqShift_smooth z
  have wc := wall_smooth g
  unfold tilt
  rw [partial_sub (φ := (-a) • sqShift z) (ψ := k • wall g) (contDiff_const.smul h) (contDiff_const.smul wc),
    partial_smul h,partial_smul wc,partial_sub (φ := (-a) • partialAt i (sqShift z))
      (ψ := k • partialAt i (wall g)) (contDiff_const.smul (smooth_partial h i))
      (contDiff_const.smul (smooth_partial wc i)),
    partial_smul (smooth_partial h i),partial_smul (smooth_partial wc i),
    partial_sqShift,partial_wall,partial_smul (φ := coord i - fun _ => z i) ((coord_smooth i).sub contDiff_const),
    partial_smul (coord_smooth i),partial_sub (coord_smooth i) contDiff_const,
    partial_const,partial_coord]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,ite_true]
  ring

theorem tilt_lap_nonneg (z : Space g) (hk : a ≤ k) (x : Space g) :
    0 ≤ HeatSelection.lap (Real.exp ∘ tilt z a k) x := by
  rw [HeatSelection.lap,Finset.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  rw [second_exp (tilt_smooth _ _ _),tilt_second]
  exact mul_nonneg (Real.exp_pos _).le
    (add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hk)) (sq_nonneg _))

def bell (z : Space g) (a : ℝ) := Real.exp ∘ ((-a) • sqShift z)

theorem bell_smooth (z : Space g) (a : ℝ) : ContDiff ℝ ∞ (bell z a) :=
  (contDiff_const.smul (sqShift_smooth z)).exp

theorem bell_lap (z : Space g) (a : ℝ) (x : Space g) :
    HeatSelection.lap (bell z a) x =
      bell z a x * (4*a^2*‖x-z‖^2-2*g.n*a) := by
  rw [HeatSelection.lap,Finset.sum_apply]
  have he : (-a) • sqShift z = tilt z a 0 := by simp [tilt]
  have hi (i : Fin g.n) : partialAt i (partialAt i (bell z a)) x =
      bell z a x * (4*a^2*‖(x-z) i‖^2 - 2*a) := by
    unfold bell
    rw [second_exp (f := (-a) • sqShift z) (contDiff_const.smul (sqShift_smooth _)),
      show partialAt i (partialAt i ((-a) • sqShift z)) x = 2*(0-a) by rw [he,tilt_second],
      partial_smul (sqShift_smooth _),partial_sqShift]
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,show coord i x = x i from rfl,
      PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← EuclideanSpace.norm_sq_eq,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Gaussian

end HeatRigidity
