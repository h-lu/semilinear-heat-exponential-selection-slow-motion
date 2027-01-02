module

public import RigidityProof.LeftCut

/-!
## Full-line extension of the normalized approximate solution
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K C : ℝ} {x p f h v q l j : Path g} {u : Input g}
  {b r : H g} {J : Linearized P b r} {hg : Allowed g} {hp : Model P}

variable {L R A : ℝ}

theorem pin_pair (hp : Model P) (n : ℕ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L R : ℝ} {x p : Path g} {b r : H g}
      {J : Linearized P b r}, b ∈ wells P → 0 < L → 1 ≤ R → L ≤ R → R ≤ L^(n+1) →
      Approx hp.geometry J R A x p →
      ∃ X Y u f h, Forced hp.geometry J (-L) R X Y u f h ∧
        Small hp.geometry (-L) R (B/R) X Y u f h ∧
        EqOn X (mult (right R) x) (Icc 0 R) ∧ EqOn Y (mult (right R) p) (Icc 0 R) := by
  obtain ⟨B,hB,h⟩ := negative_cut hp n hA
  refine ⟨B+12*A^2+1,by positivity,?_⟩
  intro L R x p b r J hb hL hR hl hr ha
  have hr' := zero_lt_one.trans_le hR
  obtain ⟨u,f,h',hu,he⟩ := ha.pin hR hA
  obtain ⟨q,j,hq,_⟩ := hu.dual
  have hx : (0 : Path g) 0 = mult (right R) x 0 := by simp [mult,ha.initial]
  have hv : ‖mult (right R) p 0‖ ≤ A := by
    simpa [mult,right] using (ha.bound _ (left_mem_Icc.mpr hr'.le)).2
  obtain ⟨z,u₀,f₀,h₀,hz,hz',hs,ht⟩ := h J hb hL hl hr hq hv
  have h₁ := right_zero hx hr'.le
  have h₂ := right_zero ht hr'.le
  refine ⟨_,_,_,_,_,⟨hz.join hu hx ht,?_⟩,?_,h₁,h₂⟩
  · have hi : right R R = 0 := by rw [right,div_self hr'.ne',sub_self]
    simp only [left_zero _ (neg_nonpos.mpr hL.le),h₁ (right_mem_Icc.mpr hr'.le),
      h₂ (right_mem_Icc.mpr hr'.le),hs,Pi.zero_apply,mult,hi,zero_smul,and_self]
  obtain ⟨H,hH,hH',he'⟩ := hz'.join he (neg_nonpos.mpr hL.le) hr'.le
  refine ⟨_,hH,hH'.trans ?_,he'⟩
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hr'.le

theorem unpin {X : Path g} {t : ℝ} (hL : 0 < L) (hR : 2*L ≤ R)
    (h : EqOn X (mult (right R) x) (Icc 0 R)) (ht : t ∈ Icc 0 L) :
    ‖x t‖^2 ≤ 4*‖X t‖^2 := by
  have hr : 0 < R := by linarith
  have hh : 1 ≤ 2*right R t := by
    unfold right
    have hi : t/R ≤ 1/2 := (div_le_div_iff₀ hr (by norm_num)).mpr (by linarith only [ht.2,hR])
    linarith
  rw [h (show t ∈ Icc 0 R from ⟨ht.1,by linarith [ht.2]⟩),mult,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [hh])

end Variation

end HeatRigidity
