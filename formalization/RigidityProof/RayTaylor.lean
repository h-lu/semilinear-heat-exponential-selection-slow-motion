module

public import RigidityProof.HalfSmoothing

/-!
## Uniform quadratic error at a fixed well and the difference of two amplitudes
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

def fluctuation (P : Problem g) (b : H g) (X : ℝ → E g) (t : ℝ) :=
  X t - label P b

def nonlinear (hp : Model P) (b : H g) (X : ℝ → E g) (t : ℝ) :=
  field hp (X t) - field hp (label P b) - V hp b (X t-label P b)

theorem Ray.linearized (h : Ray hp W S x X) (hb : b ∈ wells P) :
    Arc (V hp b) (Ici 0) (fluctuation P b X) (nonlinear hp b X) := by
  refine ((h.half hb).move (V hp b)).congr (fun _ _ => rfl) ?_
  intro t _
  simp only [nonlinear,sub_apply,zero_apply]
  abel

theorem ray_error (hp : Model P) (hS : 0 ≤ S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : ℝ → E g} {x b : H g} {a : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 ≤ a → fits b X a →
      ∀ t : ℝ, 0 ≤ t → ‖fluctuation P b X t‖ ≤ K*a ∧ ‖nonlinear hp b X t‖ ≤ K*a^2 := by
  obtain ⟨K,hK,h⟩ := cover_phase (W := W) hp S
  obtain ⟨M,hM,hm⟩ := ray_regular (W := W) hp S
  obtain ⟨D,hD,hd⟩ := field_error hp (size P S) (hS.trans (le_max_left _ _))
  refine ⟨max K (D*M^2),hK.trans (le_max_left ..),?_⟩
  intro X x b a hx hb ha hh t ht
  have hi := hm hx hb ha hh.1 t ht (.inr hh.2)
  have he := hd (jet hp b hb) (mem_size hp hb S)
    (box_mono (hx.bounded t ht) (le_max_left ..)) hi (by positivity)
  rw [← V_eq hp hb,mul_pow,← mul_assoc] at he
  exact ⟨(h hx hb ha hh.1 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ha),
    he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg a))⟩

def discrepancy (b : H g) (X Y : ℝ → E g) (t : ℝ) :=
  ((Y t).1-b) - (2:ℝ) • ((X t).1-b)

theorem double_system (hp : Model P) (hS : 0 ≤ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X Y : ℝ → E g} {x y b : H g} {a R : ℝ},
      Ray hp W S x X → Ray hp W S y Y → ∀ hb : b ∈ wells P, 0 < a →
      fits b X a → fits b Y (4*a) → y-b = (2:ℝ) • (x-b) → 0 < R → a ≤ 1/R^2 →
      ∃ p, Variation.Approx hp.geometry (jet hp b hb)
        R A (a⁻¹ • discrepancy b X Y) p := by
  obtain ⟨K,hK,h⟩ := ray_error (W := W) hp hS
  have hk := zero_lt_one.trans_le hK
  refine ⟨18*K,by positivity,?_⟩
  intro X Y x y b a R hx hy hb ha hi hj he hr hv
  let Z := a⁻¹ • (fluctuation P b Y - (2:ℝ) • fluctuation P b X)
  let F := a⁻¹ • (nonlinear hp b Y - (2:ℝ) • nonlinear hp b X)
  have hh : Arc (V hp b) (Ici 0) Z F :=
    ((hy.linearized hb).sub ((hx.linearized hb).smul 2)).smul a⁻¹
  have h₀ : (Z 0).1 = 0 := by
    simp only [Z,fluctuation,Pi.smul_apply,Pi.sub_apply,Prod.smul_fst,Prod.fst_sub,label,
      hx.initial,hy.initial,he,sub_self,smul_zero]
  have h₁ (t) (ht : 0 ≤ t) := h hx hb ha.le hi t ht
  have h₂ (t) (ht : 0 ≤ t) := h hy hb (by positivity) hj t ht
  refine ⟨_,Variation.approx_arc hp hb hr hh h₀ ?_ ?_⟩
  · intro t ht
    simp only [Z,Pi.smul_apply,Pi.sub_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le]
    rw [inv_mul_le_iff₀ ha]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg zero_le_two]
    linarith only [(h₁ _ ht.1).1,(h₂ _ ht.1).1,mul_pos hk ha]
  intro t ht
  simp only [F,Pi.smul_apply,Pi.sub_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le]
  rw [inv_mul_le_iff₀ ha]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg zero_le_two]
  have hu := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a*(18*K))
  rw [← mul_div_assoc,mul_one] at hu
  rw [← mul_div_assoc]
  linarith only [(h₁ _ ht.1).2,(h₂ _ ht.1).2,hu]

end Hamilton

end HeatRigidity
