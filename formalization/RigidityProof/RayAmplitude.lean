module

public import RigidityProof.TrackingEstimate

/-!
## A state amplitude over the whole future and a doubled initial datum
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

def amplitude (b : H g) (X : ℝ → E g) := sSup ((fun t => ‖(X t).1-b‖) '' Ici 0)

theorem covers.upper (h : covers b X a) : amplitude b X ≤ a :=
  csSup_le ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩ (by rintro _ ⟨t,ht,rfl⟩; exact h t ht)

theorem covers.at_amplitude (h : covers b X a) : covers b X (amplitude b X) := by
  intro t ht
  unfold amplitude
  refine le_csSup ?_ ⟨t,ht,rfl⟩
  exact ⟨a,by rintro _ ⟨s,hs,rfl⟩; exact h s hs⟩

theorem Ray.covers_all (h : Ray hp W S x X) (b : H g) : covers b X (amplitude b X) := by
  have hi : covers b X (S*‖ones g‖+‖b‖) := fun t ht =>
    (norm_sub_le _ _).trans (add_le_add_left (h.bounded t ht).1.norm_le _)
  exact hi.at_amplitude

theorem Ray.amp_nn (h : Ray hp W S x X) (b : H g) : 0 ≤ amplitude b X :=
  (norm_nonneg _).trans (h.covers_all b _ le_rfl)

theorem twice_bound (h : BoundedBy x a) : BoundedBy ((2:ℝ) • x) (2*a) := by
  filter_upwards [h,Lp.coeFn_smul (2:ℝ) x] with ξ h he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left h zero_le_two

theorem perturb_bound (hp : Model P) (hb : b ∈ wells P) (h : BoundedBy (x-b) a)
    (ha : a ≤ 1/2) :
    BoundedBy (b + (2:ℝ) • (x-b)) (|stateRadius P|+1) := by
  have hh := (well_bound hp hb).sub (bounded_neg (twice_bound h))
  rw [sub_neg_eq_add] at hh
  exact hh.mono (by linarith only [ha,le_abs_self (stateRadius P)])

theorem amp_root (P : Problem g) (ha : 0 < a) : ∃ d : ℝ, 0 < d ∧ d^trackDegree P = a :=
  ⟨a ^ ((trackDegree P:ℝ)⁻¹),by positivity,
    Real.rpow_inv_natCast_pow ha.le (degree_pos P).ne'⟩

theorem amplitude_double (h : covers b X a) (he : ∀ t : ℝ, 0 ≤ t →
    ‖discrepancy b X Y t‖ ≤ B) : covers b Y (2*a+B) := by
  intro t ht
  have hi := norm_le_insert' ((Y t).1-b) ((2:ℝ) • ((X t).1-b))
  rw [norm_smul,Real.norm_of_nonneg zero_le_two] at hi
  have hh := he _ ht
  unfold discrepancy at hh
  linarith only [hi,hh,h t ht]

end Hamilton

end HeatRigidity
