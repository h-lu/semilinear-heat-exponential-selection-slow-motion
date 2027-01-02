module

public import RigidityProof.Definitions

/-!
## A common high imaginary shift for bounded perturbations of the Dirichlet pair

Apply the real Green identity to the two parts of a complex field. The resulting
bound holds component by component for the product maximum norm.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral

namespace Axis
variable {V : Mat g} {X Y : CPair g} {ν K : ℝ}

def point (ν : ℝ) := Complex.I * (ν : ℂ)

theorem norm_point (ν : ℝ) : ‖point ν‖ = |ν| := by
  simp [point]

theorem parts_norm (x : HC g) : ‖x‖ ^ 2 = ‖reField x‖^2 + ‖imField x‖^2 := by
  simpa only [combine_parts] using combine_norm (reField x) (imField x)

theorem shifted_norm {x h : HC g} (hd : Dirichlet x h) (ν : ℝ) :
    |ν| * ‖x‖ ≤ ‖h - point ν • x‖ := by
  have he := hd.re.symm_inner hd.im
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs,parts_norm,parts_norm (h-point ν • x),map_sub,map_sub,
    re_smul,im_smul]
  simp only [point,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,one_mul,sub_zero,zero_add,zero_smul,zero_sub,sub_neg_eq_add]
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (reField x),he]
  nlinarith only [sq_nonneg ‖reField h‖,sq_nonneg ‖imField h‖]

theorem estimate (h : Shifted V (point ν) X Y) : |ν| * ‖X‖ ≤ ‖Y - cx V X‖ := by
  obtain ⟨ha,hb⟩ := shifted_dirichlet.mp h
  have h₁ := shifted_norm ha ν
  have h₂ := shifted_norm hb (-ν)
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at h₁ h₂
  rw [add_sub_right_comm,add_sub_cancel_right] at h₁
  rw [abs_neg,show point (-ν) = -point ν by simp [point],neg_smul,sub_neg_eq_add,
    sub_add_eq_sub_sub,sub_add_cancel,← neg_sub,norm_neg] at h₂
  rw [Prod.norm_def,Prod.norm_def,mul_max_of_nonneg _ _ (abs_nonneg ν)]
  exact max_le_max h₁ h₂

theorem bound (hV : ∀ X, ‖cx V X‖ ≤ K * ‖X‖)
    (h : Shifted V (point ν) X Y) : (|ν|-K) * ‖X‖ ≤ ‖Y‖ := by
  have he := (estimate h).trans ((norm_sub_le _ _).trans (add_le_add le_rfl (hV X)))
  linarith only [he]

theorem far (hK : 0 ≤ K) (hV : ∀ X, ‖cx V X‖ ≤ K * ‖X‖)
    (h : Shifted V (point (K+1)) X Y) : ‖X‖ ≤ ‖Y‖ := by
  have he := bound hV h
  rwa [abs_of_pos (by positivity : 0 < K+1),add_sub_cancel_left,one_mul] at he

theorem inverse (hg : Allowed g) (hK : 0 ≤ K) (hV : ∀ X, ‖cx V X‖ ≤ K * ‖X‖) :
    ∃ R : CMat g, ∀ x y, Shifted V (point (K+1)) x y ↔ x = R y := by
  apply shifted_regular_of_kernel hg
  intro x hx
  have h := far hK hV hx
  rw [norm_zero] at h
  exact norm_le_zero_iff.mp h

theorem compact_range (hg : Allowed g) (hK : 0 ≤ K) :
    ∃ S : Set (CPair g), IsCompact S ∧
      ∀ V : Mat g, (∀ X, ‖cx V X‖ ≤ K * ‖X‖) →
      ∀ x y, Shifted V (point (K+1)) x y → ‖y‖ = 1 → x ∈ S := by
  obtain ⟨S,hS,h⟩ := (cx_compact_of (compact hg)).image_closedBall_subset_compact (2*K+2)
  refine ⟨S,hS,fun V hV x y he hy => h ⟨_,?_,((shifted_iff hg).mp he).symm⟩⟩
  have hx := (far hK hV he).trans_eq hy
  apply mem_closedBall_zero_iff.mpr
  rw [sub_apply,smul_apply,one_apply_eq_self]
  apply (norm_sub_le _ _).trans
  rw [hy]
  apply (add_le_add le_rfl (norm_sub_le _ _)).trans
  rw [norm_smul,norm_point,abs_of_pos (by positivity : 0 < K+1)]
  linarith only [hV x,mul_le_of_le_one_right hK hx,hx]

end Axis

end HeatRigidity
