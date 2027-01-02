module

public import RigidityProof.SteadySizes

/-!
## Multiplication by continuous functions of Dirichlet solutions
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Elliptic
variable {f : ℝ → ℝ} {K : ℝ}

def smoothing (g : Geometry) := nashFactor g * ((gap g)⁻¹ + 10)

theorem smoothing_pos (hg : Allowed g) : 0 < smoothing g :=
  mul_pos (nashFactor_pos _) (add_pos (inv_pos.mpr (gap_pos hg)) (by norm_num))

theorem smooth_bound (hg : Allowed g) (x : H g) :
    BoundedBy (poisson hg x) (smoothing g * ‖x‖) := by
  have h := (poisson_spec hg x).bounded hg
  rw [norm_neg] at h
  have hh : ‖poisson hg x‖ ≤ (gap g)⁻¹*‖x‖ := poissonLinear_bound hg x
  apply h.mono
  unfold smoothSize smoothing
  linarith only [mul_le_mul_of_nonneg_left hh (nashFactor_pos g).le]

def super (hg : Allowed g) (f : ℝ → ℝ) (x : H g) :=
  Classical.epsilon (fun L : H g →L[ℝ] H g => ActsAs L (fun ξ => f (poisson hg x ξ)))

theorem super_spec (hg : Allowed g) (hf : Continuous f) (x : H g) :
    ActsAs (super hg f x) (fun ξ => f (poisson hg x ξ)) := by
  let R := smoothing g * ‖x‖
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  exact Classical.epsilon_spec (multiply_exists (hf.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (poisson hg x)))
    (Eventually.mono (smooth_bound hg x) (fun ξ h => hK (poisson hg x ξ) (abs_le.mp h))))

theorem op_bound {B : H g →L[ℝ] H g} {m : Space g → ℝ} (h : ActsAs B m) (hk : 0 ≤ K)
    (he : ∀ᵐ ξ ∂dx g, |m ξ| ≤ K) : ‖B‖ ≤ K := by
  apply B.opNorm_le_bound hk
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h x,he] with ξ hh hv
  rw [hh,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

theorem op_diff {B C : H g →L[ℝ] H g} {m n : Space g → ℝ}
    (h : ActsAs B m) (h' : ActsAs C n) : ActsAs (B-C) (fun ξ => m ξ - n ξ) := by
  intro x
  filter_upwards [h x,h' x,Lp.coeFn_sub (B x) (C x)] with ξ hi hj he
  rw [sub_apply,he,Pi.sub_apply,hi,hj,sub_mul]

def product (hg : Allowed g) : H g →L[ℝ] H g →L[ℝ] H g :=
  LinearMap.mkContinuous
    ({ toFun := super hg id
       map_add' := by
         intro x y
         apply ContinuousLinearMap.ext
         intro v
         apply Lp.ext
         filter_upwards [super_spec hg continuous_id (x+y) v,super_spec hg continuous_id x v,
           super_spec hg continuous_id y v,Lp.coeFn_add (poisson hg x) (poisson hg y),
           Lp.coeFn_add (super hg id x v) (super hg id y v)] with ξ h₁ h₂ h₃ h₄ h₅
         simp only [add_apply,h₁,map_add,h₄,h₅,h₂,h₃,id_eq,Pi.add_apply,add_mul]
       map_smul' := by
         intro c x
         apply ContinuousLinearMap.ext
         intro v
         apply Lp.ext
         filter_upwards [super_spec hg continuous_id (c • x) v,super_spec hg continuous_id x v,
           Lp.coeFn_smul c (poisson hg x),Lp.coeFn_smul c (super hg id x v)] with ξ h₁ h₂ h₃ h₄
         simp only [RingHom.id_apply,smul_apply,h₁,map_smul,h₃,h₄,h₂,
           id_eq,Pi.smul_apply,smul_eq_mul,mul_assoc] } : H g →ₗ[ℝ] H g →L[ℝ] H g)
    (smoothing g) (fun x => op_bound (super_spec hg continuous_id x)
      (mul_nonneg (smoothing_pos hg).le (norm_nonneg _)) (smooth_bound hg x))

def bind {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E →L[ℝ] E →L[ℝ] E) :
    (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (p.precomp (E →L[ℝ] E) (τ := RingHom.id ℝ)).comp (ContinuousLinearMap.compL ℝ E E E)

def secondSlot (hg : Allowed g) := bind (product hg)

theorem secondSlot_spec (hg : Allowed g) (hf : Continuous f) (x h : H g) :
    ActsAs (secondSlot hg (super hg f x) h) (fun ξ => f (poisson hg x ξ)*poisson hg h ξ) := by
  intro v
  change ∀ᵐ ξ ∂dx g, super hg f x (super hg id h v) ξ = f (poisson hg x ξ)*poisson hg h ξ * v ξ
  filter_upwards [super_spec hg hf x (super hg id h v),super_spec hg continuous_id h v] with ξ hx hv
  rw [hx,hv,id_eq,mul_assoc]

end Elliptic

end HeatRigidity
