module

public import RigidityProof.RestDynamics

/-!
## Chain rule for a bounded test paired with the reaction on an H-differentiable path
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton

variable {R A a t : ℝ} {φ v b : H g} {x : Path g}

theorem test_deriv (hv : HasDerivAt x v t) (φ : H g) :
    HasDerivAt (fun r => ⟪φ,x r⟫_ℝ) ⟪φ,v⟫_ℝ t := by
  simpa using HasDerivAt.inner ℝ (hasDerivAt_const t φ) hv

theorem reaction_deriv (hp : Model P) (hx : ∀ r, BoundedBy (x r) R)
    (hv : HasDerivAt x v t) (hφ : BoundedBy φ A) :
    HasDerivAt (fun r => ⟪φ,react P (x r)⟫_ℝ) ⟪φ,Q P (x t) v⟫_ℝ t := by
  obtain ⟨L,hL,he⟩ := hp.taylor_bound R
  rw [← (potential hp (hx t)).symm,hasDerivAt_iff_tendsto_slope]
  have hs := hasDerivAt_iff_tendsto_slope.mp hv
  have hu := (tendsto_const_nhds (x := Q P (x t) φ)).inner (𝕜 := ℝ) hs
  have h₁ := ((hv.continuousAt.tendsto.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)).sub
    (tendsto_const_nhds (x := x t))).norm
  rw [sub_self,norm_zero] at h₁
  have h₂ := ((tendsto_const_nhds (x := A*L)).mul hs.norm).mul h₁
  rw [mul_zero] at h₂
  apply limit_close hu
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h₂
  intro r
  have h := he.pair (hx t) (hx r) (reaction hp (hx t)) (reaction hp (hx r)) hφ
    (potential hp (hx t) φ)
  simp only [slope_def_module,real_inner_smul_right,smul_eq_mul,← inner_sub_right,
    Real.norm_eq_abs,norm_smul,← mul_sub,abs_mul]
  simp only [inner_sub_right] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (r-t)⁻¹)]

def changeReaction (P : Problem g) (b : H g) (a : ℝ) (x : H g) : H g :=
  if a = 0 then Q P b x else a⁻¹ • (react P (b+a • x)-react P b)

theorem change_deriv (hp : Model P) (hb : b ∈ wells P)
    (hx : ∀ r, BoundedBy (b+a • x r) R) (hv : HasDerivAt x v t) (hφ : BoundedBy φ A) :
    HasDerivAt (fun r => ⟪φ,changeReaction P b a (x r)⟫_ℝ)
      ⟪φ,Q P (b+a • x t) v⟫_ℝ t := by
  by_cases ha : a = 0
  · subst a
    have hq := potential hp (well_bound hp hb)
    simp only [changeReaction,ite_true,zero_smul,add_zero,← hq.symm]
    exact test_deriv hv _
  have hd : HasDerivAt (fun r => b+a • x r) (a • v) t :=
    (hv.const_smul a).const_add b
  have he := ((reaction_deriv hp hx hd hφ).sub_const ⟪φ,react P b⟫_ℝ).const_mul a⁻¹
  simpa only [changeReaction,ite_eq_right ha,map_smul,real_inner_smul_right,
    inv_mul_cancel_left₀ ha,inner_sub_right] using he

theorem force_fst (hp : Model P) (hb : b ∈ wells P) (a : ℝ) (X : E g) :
    (force hp b a X).1 = Switch.inside hp.geometry X.2-changeReaction P b a X.1 := by
  by_cases ha : a = 0
  · subst a
    simp only [force,changeReaction,ite_true,V_eq hp hb,frame,blocks_apply,
      Q_eq hp (well_bound hp hb) (jet hp b hb)]
  simp only [force,ite_eq_right ha,Prod.smul_fst,Prod.fst_sub,field,lift,label,
    Prod.snd_add,Prod.smul_snd,Prod.fst_add,changeReaction]
  rw [sub_sub_sub_comm,← map_sub,add_sub_cancel_left,map_smul,smul_sub,inv_smul_smul₀ ha]

end Hamilton

end HeatRigidity
