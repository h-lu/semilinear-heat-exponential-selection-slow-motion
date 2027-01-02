module

public import RigidityProof.DrivenDifference

/-!
## Integrated cost of the forcing in the adjusted equation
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

theorem sqPair_four (x y z w : E g) :
    sqPair (x-y+z+w) ≤ 4*(sqPair x+sqPair y+sqPair z+sqPair w) := by
  have h (x y z w : H g) : ‖x-y+z+w‖^2 ≤ 4*(‖x‖^2+‖y‖^2+‖z‖^2+‖w‖^2) := by
    rw [add_assoc]
    linarith only [add_norm_sq (x-y) (z+w),sub_norm_sq x y,add_norm_sq z w]
  simp only [sqPair,pairSq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  linarith only [h x.1 y.1 z.1 w.1,h x.2 y.2 z.2 w.2]

theorem uniform_V (hp : Model P) : ∃ K : ℝ, 0 < K ∧ ∀ b ∈ wells P, ‖V hp b‖ ≤ K := by
  obtain ⟨K,hK⟩ := hp.wells_compact.exists_bound_of_continuousOn (V_cont hp)
  exact ⟨|K|+1,by positivity,fun b hb =>
    (hK _ hb).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem free_bound (hg : Allowed g) (hu : LinearHeat R x 0 u) (ht : t ∈ Icc 0 R) :
    ‖u t‖ ≤ ‖x‖ := by
  simpa only [hu.initial] using hu.norm_anti hg le_rfl ht.1 ht.2

theorem remainder_integral (hx : Driven hp S R X G) (hy : Driven hp S R Y 0)
    (hu : LinearHeat R x 0 u) (hk : ‖V hp b‖ ≤ K) :
    (∫ t, sqPair (remainder hp b X Y u G t) ∂dt 0 R) ≤
    4*((∫ t, sqPair (nonlinear hp b X t) ∂dt 0 R) +
      (∫ t, sqPair (nonlinear hp b Y t) ∂dt 0 R) + R*(2*(K*‖x‖)^2) +
      (∫ t, ‖G t‖^2 ∂dt 0 R)) := by
  have hK := (norm_nonneg _).trans hk
  have h₁ : Integrable (fun t => sqPair (nonlinear hp b X t)) (dt 0 R) :=
    pair_integrable (dt_memLp (hx.taylor b).fst 2) (dt_memLp (hx.taylor b).snd 2)
  have h₂ : Integrable (fun t => sqPair (nonlinear hp b Y t)) (dt 0 R) :=
    pair_integrable (dt_memLp (hy.taylor b).fst 2) (dt_memLp (hy.taylor b).snd 2)
  obtain ⟨hf,hh⟩ := remainder_mem hx hy hu.continuous b
  have hf' : Integrable (fun t => sqPair (remainder hp b X Y u G t)) (dt 0 R) :=
    pair_integrable hf hh
  have h₃ : Integrable (fun _ => 2*(K*‖x‖)^2) (dt 0 R) := integrable_const _
  have h₄ := norm_sq_integrable hx.force
  have hi := integral_mono_ae hf'
    ((((h₁.add h₂).add h₃).add h₄).const_mul 4) ((dt_ae_closed 0 R).mono fun t ht => by
      have hv : ‖(u t,(0:H g))‖ ≤ ‖x‖ := max_le (free_bound hp.geometry hu ht) (by simp)
      have hb := sqPair_le (((V hp b).le_opNorm (u t,0)).trans
        (mul_le_mul hk hv (norm_nonneg _) hK))
      have hg : sqPair (G t,0) = ‖G t‖^2 := by simp [sqPair,pairSq]
      exact (sqPair_four _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl hb) hg.le) (by norm_num)))
  simpa only [integral_const_mul,integral_add' ((h₁.add h₂).add h₃) h₄,
    integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const,dt_univ hu.nonneg,
    sub_zero,smul_eq_mul,mul_left_comm R (2:ℝ)] using hi

end Hamilton

end HeatRigidity
