module

public import RigidityProof.Flux
public import RigidityProof.FieldCalculus

/-!
## Normalized backward test and the heat equation in the spatial Hilbert space
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Gaussian
variable {s t T ε : ℝ} {x y h : H g} {z : Space g}

def factor (g : Geometry) (t : ℝ) := (4*Real.pi*t)^(-(g.n:ℝ)/2)

def K (z : Space g) (t : ℝ) := factor g t • bell z ((4*t)⁻¹)

def ΔK (z : Space g) (t : ℝ) := factor g t • HeatSelection.lap (bell z ((4*t)⁻¹))

theorem factor_pos (g : Geometry) (ht : 0 < t) : 0 < factor g t := by
  unfold factor; positivity

theorem K_smooth (z : Space g) (t : ℝ) : ContDiff ℝ ∞ (K z t) :=
  contDiff_const.smul (bell_smooth _ _)

theorem ΔK_smooth (z : Space g) (t : ℝ) : ContDiff ℝ ∞ (ΔK z t) :=
  contDiff_const.smul (lap_smooth (bell_smooth _ _))

theorem K_apply (z : Space g) (t : ℝ) (x : Space g) :
    K z t x = factor g t * Real.exp (-((4*t)⁻¹)*‖x-z‖^2) := rfl

theorem K_pos (z : Space g) (ht : 0 < t) (x : Space g) : 0 < K z t x :=
  mul_pos (factor_pos g ht) (Real.exp_pos _)

theorem ΔK_apply (z : Space g) (t : ℝ) (x : Space g) :
    ΔK z t x = K z t x * (4*((4*t)⁻¹)^2*‖x-z‖^2-2*g.n*((4*t)⁻¹)) := by
  rw [ΔK,Pi.smul_apply,bell_lap,K,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem K_deriv (z : Space g) (ht : 0 < t) (x : Space g) :
    HasDerivAt (fun r => K z r x) (ΔK z t x) t := by
  have ht' : 4*Real.pi*t ≠ 0 := by positivity
  have hf := ((hasDerivAt_id' t).const_mul (4*Real.pi)).rpow_const
    (p := -(g.n:ℝ)/2) (Or.inl ht')
  have hv := (((hasDerivAt_id' t).const_mul 4).inv (by dsimp; positivity)).neg
  have hd := hf.mul ((hv.mul_const (‖x-z‖^2)).exp)
  rw [ΔK_apply,K_apply]
  unfold factor
  convert hd using 1 <;> try rfl
  simp only [Pi.neg_apply,Pi.inv_apply]
  rw [Real.rpow_sub_one ht']
  field_simp
  ring

theorem K_cont (z : Space g) (hT : t < T) :
    ContinuousOn (Function.uncurry (fun r => K z (T-r))) (cylinder g s t) := by
  have ht : ∀ p ∈ cylinder g s t, 0 < T-p.1 :=
    fun _ h => sub_pos.mpr (h.1.2.trans_lt hT)
  change ContinuousOn (fun p : ℝ × Space g => K z (T-p.1) p.2) _
  simp only [K_apply,factor]
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const (by fun_prop)
    intro p hp
    exact Or.inl (mul_pos (by positivity) (ht p hp)).ne'
  · apply ContinuousOn.rexp
    apply ContinuousOn.mul _ (by fun_prop)
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (by fun_prop)
    intro p hp
    exact (mul_pos (by positivity) (ht p hp)).ne'

theorem ΔK_cont (z : Space g) (hT : t < T) :
    ContinuousOn (Function.uncurry (fun r => -ΔK z (T-r))) (cylinder g s t) := by
  have hi : ContinuousOn (fun p : ℝ × Space g => (4*(T-p.1))⁻¹) (cylinder g s t) :=
    ContinuousOn.inv₀ (by fun_prop) fun _ hp =>
      (mul_pos (by norm_num) (sub_pos.mpr (hp.1.2.trans_lt hT))).ne'
  change ContinuousOn (fun p : ℝ × Space g => -ΔK z (T-p.1) p.2) _
  simp only [ΔK_apply]
  refine ((K_cont (s := s) z hT).mul ?_).neg
  exact (((continuousOn_const.mul (hi.pow 2)).mul (by fun_prop)).sub
    (continuousOn_const.mul hi))

def kernel (z : Space g) (t : ℝ) := field (K z t) (K_smooth z t).continuous

def backwardD (z : Space g) (t : ℝ) := field (-ΔK z t) (ΔK_smooth z t).continuous.neg

theorem kernel_primitive (z : Space g) (hT : t < T) :
    Primitive s t (fun r => kernel z (T-r)) (fun r => backwardD z (T-r)) := by
  apply field_primitive (fun r => (K_smooth z (T-r)).continuous)
    (fun r => (ΔK_smooth z (T-r)).continuous.neg) (ΔK_cont z hT)
  intro x r hr
  have h := (K_deriv z (sub_pos.mpr (hr.2.trans_lt hT)) x).comp r
    ((hasDerivAt_id' r).const_sub T)
  rw [Pi.neg_apply]
  simpa only [Function.comp_def,mul_neg,mul_one] using h

theorem kernel_flux (hg : Allowed g) (hy : Dirichlet y h) (hp : Positive y)
    (z : Space g) (ht : 0 < t) :
    ⟪y,backwardD z t⟫_ℝ + ⟪h,kernel z t⟫_ℝ ≤ 0 := by
  have he : -ΔK z t = (-(factor g t)) • HeatSelection.lap (bell z ((4*t)⁻¹)) :=
    (neg_smul _ _).symm
  have hd : backwardD z t = -factor g t • field (HeatSelection.lap (bell z ((4*t)⁻¹)))
      (lap_smooth (bell_smooth _ _)).continuous := by
    rw [backwardD,← field_smul]
    congr 1
  have hx : kernel z t = factor g t • field (bell z ((4*t)⁻¹)) (bell_smooth _ _).continuous :=
    field_smul _ _
  rw [hd,hx,real_inner_smul_right,real_inner_smul_right,neg_mul,
    neg_add_nonpos_iff]
  exact mul_le_mul_of_nonneg_left (flux hg hy hp z (by positivity)) (factor_pos g ht).le

end Gaussian

end HeatRigidity
