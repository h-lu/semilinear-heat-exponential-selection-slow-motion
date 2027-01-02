module

public import RigidityProof.RayRelative

/-!
## Uniform phase displacement, attraction to the well set and the exact affine charge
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

theorem phase_relative (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : ℝ → E g} {x b : H g}, Ray hp W S x X → b ∈ wells P →
      ∀ t, 0 ≤ t → ‖X t-label P b‖ ≤ K*‖x-b‖ := by
  obtain ⟨C,hC,hc⟩ := cover_phase (W := W) hp S
  obtain ⟨K,hK,hk⟩ := relative_state hp hw hm h hS
  refine ⟨C*K,one_le_mul_of_one_le_of_one_le hC hK,?_⟩
  intro X x b hx hb t ht
  rw [mul_assoc]
  exact hc hx hb (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _)) (hk hx hb) t ht

theorem well_capture (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {X : ℝ → E g} {x b : H g}, Ray hp W S x X → b ∈ wells P →
      ∀ t, L ≤ t → Metric.infDist (X t).1 (wells P) ≤ ε*‖x-b‖ := by
  obtain ⟨K,hK,hk⟩ := relative_state hp hw hm h hS
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨L,hL,hl⟩ := ray_contraction hp hw hm h hS (div_pos hε hK')
  refine ⟨L,hL,?_⟩
  intro X x b hx hb t ht
  obtain ⟨c,hc,he⟩ := ray_label h hS hx
  have hi := hl hx hb (mul_nonneg hK'.le (norm_nonneg _)) (hk hx hb) he ht
  rw [← mul_assoc,div_mul_cancel₀ _ hK'.ne',← dist_eq_norm] at hi
  exact (Metric.infDist_le_dist_of_mem hc).trans hi

theorem affine_value (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x b : H g}, BoundedBy x R → b ∈ wells P →
      |W x-charge W b (steadyPrice P b) x| ≤ K*‖x-b‖^2 := by
  have hs : 0 ≤ size P R := hR.trans (le_max_left ..)
  obtain ⟨S,C,hS,he⟩ := ray_exists hp hw hs
  obtain ⟨A,hA,ha⟩ := phase_relative hp hw hm h hS
  have hA' := zero_lt_one.trans_le hA
  refine ⟨A+|C|,by positivity,?_⟩
  intro x b hx hb
  have hb' : BoundedBy b (size P R) := (mem_size hp hb R).1
  have hx' := hx.mono (show R ≤ size P R from le_max_left ..)
  obtain ⟨X,hy,hsx,_⟩ := he x hx'
  obtain ⟨Y,hz,hsb,_⟩ := he b hb'
  have hp₀ : -(Y 0).2 = steadyPrice P b := by
    have hi := ha hz hb 0 le_rfl
    rw [sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hi
    rw [hi,label,neg_neg]
  have hp₁ : ‖-(X 0).2-steadyPrice P b‖ ≤ A*‖x-b‖ := by
    rw [← norm_neg,neg_sub,show steadyPrice P b-(-(X 0).2) =
      (X 0).2-(-steadyPrice P b) by abel]
    exact (max_le_iff.mp (ha hy hb 0 le_rfl)).2
  have hl := hsx b hb'
  have hu := hsb x hx'
  rw [hp₀] at hu
  rw [norm_sub_rev b,← neg_sub x b,inner_neg_right] at hl
  have hi := (neg_le_abs _).trans ((abs_real_inner_le_norm (-(X 0).2-steadyPrice P b) (x-b)).trans
    (mul_le_mul_of_nonneg_right hp₁ (norm_nonneg _)))
  rw [inner_sub_left] at hi
  have hj := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ‖x-b‖)
  unfold charge
  exact abs_le.mpr ⟨by linarith only [hl,hi,hj],by
    linarith only [hu,hj,mul_nonneg hA'.le (sq_nonneg ‖x-b‖)]⟩

end Hamilton

end HeatRigidity
