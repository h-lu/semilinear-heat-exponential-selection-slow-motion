module

public import RigidityProof.RayTaylor

/-!
## Integer exponents balancing the two errors in the doubling argument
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

/-- At radius a = d^m the comparison error is of order a*d. -/
def trackDegree (P : Problem g) := 32*multiplicity P+4

theorem degree_pos (P : Problem g) : 0 < trackDegree P := by unfold trackDegree; omega

theorem tracking_scales (hp : Model P) (hL : 1 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ l R : ℝ, L ≤ l ∧ 2*l ≤ R ∧ R ≤ l^(2*multiplicity P+1) ∧
        d^trackDegree P ≤ 1/R^2 ∧ (l^multiplicity P)^2/R = d^2 ∧
        1/l^tailPower P ≤ d^trackDegree P*d := by
  let n := multiplicity P
  have hn : 0 < n := multiplicity_pos hp
  have hl := zero_lt_one.trans_le hL
  refine ⟨min (1/2) L⁻¹,by positivity,(min_le_left ..).trans (by norm_num),fun d hd h => ?_⟩
  have hh : 2 ≤ d⁻¹ := by rw [le_inv_comm₀ (by norm_num) hd]; simpa using (le_min_iff.mp h).1
  have h₁ : 1 ≤ d⁻¹ := by linarith
  have h₂ : L ≤ d⁻¹ := (le_inv_comm₀ hl hd).mpr (le_min_iff.mp h).2
  have hd' : d ≤ 1 := (le_min_iff.mp h).1.trans (by norm_num)
  refine ⟨(d⁻¹)^8,(d⁻¹)^(16*n+2),?_,?_,?_,?_,?_,?_⟩
  · exact h₂.trans (le_self_pow₀ h₁ (by decide))
  · have hi : 2*(d⁻¹)^8 ≤ (d⁻¹)^9 := by rw [pow_succ' _ 8]; exact mul_le_mul_of_nonneg_right hh (by positivity)
    exact hi.trans (pow_le_pow_right₀ h₁ (by omega))
  · rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (by unfold n; omega)
  · rw [← pow_mul,inv_pow,one_div,inv_inv,show (16*n+2)*2 = trackDegree P by
      unfold trackDegree; omega]
  · rw [← pow_mul,← pow_mul,show 16*n+2 = 8*(multiplicity P*2)+2 by unfold n; omega,
      pow_add,div_mul_eq_div_div,div_self (by positivity),one_div,inv_pow,inv_inv]
  rw [← pow_mul,one_div,inv_pow,inv_inv,← pow_succ]
  exact pow_le_pow_of_le_one hd.le hd' (by unfold tailPower trackDegree Axis.multiplicity; omega)

end Hamilton

end HeatRigidity
