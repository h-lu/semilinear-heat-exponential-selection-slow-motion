module

public import RigidityProof.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
## First Dirichlet rate and the integrable kernel in Appendix B.1
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.PrincipalHeat

theorem mode_energy (hg : Allowed g) (p : Mode g) {x y : H g} (hd : Dirichlet x y) :
    (p.rate - 1) * ‖x‖ ^ 2 ≤ -⟪x,y⟫_ℝ := by
  have h := (sq_nonneg _).trans (p.ground.residual hg hd)
  rw [smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem firstRate_mode (hg : Allowed g) (p : Mode g) :
    IsLeast (dirichletRates g) (p.rate - 1) := by
  refine ⟨⟨p.φ, p.ground.ne, ?_⟩, ?_⟩
  · rw [neg_sub, sub_smul, one_smul]
    exact p.graph
  rintro r ⟨x,hx,hd⟩
  have h := mode_energy hg p hd
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, neg_neg] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hx))

theorem firstRate_least (hg : Allowed g) :
    IsLeast (dirichletRates g) (firstRate g) := by
  obtain ⟨p⟩ := exists_mode hg
  have h := firstRate_mode hg p
  rwa [firstRate, h.csInf_eq]

theorem sharp_energy (hg : Allowed g) {x y : H g} (hd : Dirichlet x y) :
    firstRate g * ‖x‖ ^ 2 ≤ -⟪x,y⟫_ℝ := by
  obtain ⟨p⟩ := exists_mode hg
  rw [firstRate, (firstRate_mode hg p).csInf_eq]
  exact mode_energy hg p hd

theorem gap_le_firstRate (hg : Allowed g) : gap g ≤ firstRate g := by
  obtain ⟨x,hx,hd⟩ := (firstRate_least hg).1
  have h := hd.energy hg
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, neg_neg] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hx))

theorem firstRate_pos (hg : Allowed g) : 0 < firstRate g :=
  (gap_pos hg).trans_le (gap_le_firstRate hg)

theorem kernelBound_nonneg (g : Geometry) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kernelBound g t := by unfold kernelBound; positivity

theorem kernelBound_integrable (hg : Allowed g) :
    IntegrableOn (kernelBound g) (Ioi 0) := by
  have hn : (g.n : ℝ) ≤ 3 := by exact_mod_cast hg.2.1
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < -(g.n : ℝ) / 4 by linarith) one_pos (half_pos (firstRate_pos hg))
  apply (hi.const_mul ((4 * Real.pi) ^ (-(g.n : ℝ) / 4))).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  dsimp [kernelBound]
  rw [Real.mul_rpow (by positivity) (show 0 ≤ t from le_of_lt ht),
    Real.rpow_one, mul_assoc, show -(firstRate g / 2) * t = -firstRate g * t / 2 by ring]

end HeatRigidity
