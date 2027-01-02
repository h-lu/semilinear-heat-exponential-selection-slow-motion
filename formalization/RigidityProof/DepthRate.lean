module

public import RigidityProof.InitialPrice

/-!
## Dissipation plus half the terminal memory, Section 9.2

The signed cost difference G is retained in the differential inequality.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {T t G μ K a : ℝ} {d f h H : ℝ → ℝ}

def depthRate (P : Problem g) (k : ℕ) := α₀ P / (k:ℝ)^2
def mass (P : Problem g) (k : ℕ) := B P * (k:ℝ)^2

theorem depthRate_eq (P : Problem g) (k : ℕ) : depthRate P k = 2 * speed P k := by
  rw [depthRate,speed,scales_eq]
  simp only [Bounds.a]
  ring

theorem depthRate_pos (hp : Model P) (hk : 8 ≤ k) : 0 < depthRate P k :=
  (depthRate_eq P k).symm ▸ mul_pos two_pos (speed_pos hp hk)

theorem cast_eight (hk : 8 ≤ k) : (8:ℝ) ≤ k := by exact_mod_cast hk

theorem index_one (hk : 8 ≤ k) : (1:ℝ) ≤ k := by linarith only [cast_eight hk]

theorem mass_one (hp : Model P) (hk : 8 ≤ k) : 1 ≤ mass P k := by
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (le_add_of_nonneg_right (L_pos hp).le))) (one_le_pow₀ (index_one hk))

theorem speed_budget (hp : Model P) (hk : 8 ≤ k) :
    depthRate P k ≤ μ₀ g / 2 ∧ depthRate P k * mass P k ≤ μ₀ g / 4 := by
  have hμ := μ₀_pos hp.geometry
  have hk' := positive_index hk
  have hl := α₀_pos hp
  have hb := B_pos hp
  have h₀ : α₀ P ≤ 1 / (2 * B P * (1 + 2/μ₀ g)) := min_le_right ..
  rw [depthRate,mass,div_mul_eq_mul_div,show α₀ P*(B P*(k:ℝ)^2) = α₀ P*B P*(k:ℝ)^2 by ring,
    mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · exact (div_le_self hl.le (one_le_pow₀ (index_one hk))).trans (min_le_left ..)
  rw [le_div_iff₀ (by positivity),mul_assoc,← mul_assoc,add_comm (1:ℝ) _,mul_add,
    ← mul_div_assoc] at h₀
  field_simp at h₀
  linarith only [h₀,mul_pos (mul_pos hl hb) hμ]

theorem primitive_decay (hd : Primitive 0 T d f) (ht : t ∈ Icc 0 T)
    (he : ∀ᵐ r ∂dt 0 T, a*d r + f r ≤ 0) :
    d t ≤ Real.exp (-(a*t))*d 0 := by
  rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  have hh := (Cubic.exp_weight 0 t a ht.1).prod (hd.restrict le_rfl ht.2) ht.1
  have hi := integral_nonpos_of_ae (μ := dt 0 t)
    (f := fun r => Real.exp (a*r)*a*d r + Real.exp (a*r)*f r) (by
      filter_upwards [ae_mono (dt_mono le_rfl ht.2) he] with r hr
      simp only [Pi.zero_apply]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (a*r)).le hr])
  rw [hh.change ht.1,mul_zero,Real.exp_zero,one_mul] at hi
  exact sub_nonpos.mp hi

theorem integrate_depth (hd : Primitive 0 T d (fun r => -f r))
    (hh : Primitive 0 T H (fun r => h r-μ*H r)) (ht : t ∈ Icc 0 T)
    (hn : ∀ r ∈ Icc 0 T, 0 ≤ H r) (hf : ∀ᵐ r ∂dt 0 T, 0 ≤ f r ∧ h r ≤ f r)
    (h₀ : d 0 ≤ G+K) (h₁ : H 0 = 1)
    (he : ∀ᵐ r ∂dt 0 T, d r ≤ G+K*(f r+H r))
    (hμ : μ ≤ 1) (ha : 0 < a) (ha' : a ≤ μ/2) (hak : a*K ≤ μ/4) (hk : 1 ≤ K) :
    d t ≤ G + 2*K*Real.exp (-(a*t)) := by
  have hc : Primitive 0 T (fun _ => -G) (fun _ => (0:ℝ)) := by
    exact ⟨integrable_const _,fun _ _ => by simp⟩
  have hp := (hd.add (hh.const_mul (1/2))).add hc
  have hi := primitive_decay (a := a) hp ht (by
    filter_upwards [hf,he,dt_ae_closed 0 T] with r hr he hr'
    have hc' : a*K ≤ 1/2 := by linarith only [hμ,hak]
    have hw : a*K + (a-μ)/2 ≤ 0 := by linarith only [hak,ha']
    linarith only [mul_le_mul_of_nonneg_left he ha.le,hr.2,
      mul_le_mul_of_nonneg_right hc' hr.1,mul_nonpos_of_nonpos_of_nonneg hw (hn r hr')])
  rw [h₁] at hi
  have h₂ : d 0 + 1/2*1 + -G ≤ 2*K := by linarith only [hk,h₀]
  linarith only [hi,hn t ht,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(a*t))).le]

end HeatRigidity
