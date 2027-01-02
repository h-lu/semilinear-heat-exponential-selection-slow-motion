module

public import RigidityProof.RayDoubling

/-!
## A summable allowance for repeatedly doubling the initial deviation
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

theorem oscillation_step {ε q e : ℝ} (_hε : 0 < ε) (hA : 0 < A) (hK : 0 < K)
    (hd : 0 < d) (ha : 0 < a) (hq : q*d ≤ e) (he : 0 < e)
    (h : (ε+2)*K ≤ 2*A*(q-1))
    (hs : ‖discrepancy b X Y s‖ ≤ K*d*a) (ht : ‖discrepancy b X Y t‖ ≤ K*d*a)
    (hy : ‖(Y t).1-(Y s).1‖ ≤ (ε-A*e)*((2+K*d)*a)) :
    ‖(X t).1-(X s).1‖ ≤ (ε-A*d)*a := by
  have hi := norm_le_insert' ((2:ℝ) • ((X t).1-(X s).1)) ((Y t).1-(Y s).1)
  rw [norm_sub_rev ((2:ℝ) • _),← discrepancy_change b,norm_smul,Real.norm_of_nonneg zero_le_two] at hi
  have hh := (norm_sub_le _ _).trans (add_le_add ht hs)
  have hu := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*A*a)
  have hv := mul_le_mul_of_nonneg_right h (mul_pos hd ha).le
  have hw : 0 ≤ A*e*K*d*a := by positivity
  linarith only [hi,hh,hu,hv,hw,hy]

theorem oscillation_parameters (P : Problem g) {ε α K : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hK : 0 < K) :
    ∃ q A B : ℝ, 1 < q ∧ q^trackDegree P ≤ 2 ∧ 0 < A ∧ 0 < B ∧ B ≤ α ∧
      (ε+2)*K ≤ 2*A*(q-1) ∧
      ∀ d : ℝ, 0 < d → d^trackDegree P ≤ 3*B → A*d ≤ ε/2 := by
  obtain ⟨q,hq,h₁,h₂⟩ := exists_pow_btwn (degree_pos P).ne'
    (by norm_num : (1:ℝ)<2) zero_lt_two
  have hq' : 1 < q := lt_of_not_ge (fun h => h₁.not_ge (pow_le_one₀ hq.le h))
  let A := (ε+2)*K/(2*(q-1))
  have hA : 0 < A := by have := sub_pos.mpr hq'; unfold A; positivity
  let B := min α ((ε/2/A)^trackDegree P/3)
  refine ⟨q,A,B,hq',h₂.le,hA,by unfold B; positivity,min_le_left ..,?_,?_⟩
  · rw [mul_comm 2, mul_assoc]
    exact le_of_eq (div_mul_cancel₀ _ (by have := sub_pos.mpr hq'; positivity :
      2*(q-1) ≠ 0)).symm
  intro d hd he
  rw [← le_div_iff₀' hA]
  apply (pow_le_pow_iff_left₀ hd.le (by positivity) (degree_pos P).ne').mp
  exact he.trans (by linarith only [show B ≤ (ε/2/A)^trackDegree P/3 from min_le_right ..])

theorem absolute_oscillation (h : rayPower hp W) (hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {X : ℝ → E g} {x : H g} {s t : ℝ},
      Ray hp W S x X → T ≤ s → T ≤ t → ‖(X t).1-(X s).1‖ ≤ ε := by
  obtain ⟨M,hM,hm⟩ := tail_oscillation h hS
  have hn : 0 < tailPower P := by unfold tailPower; omega
  have hu : Tendsto (fun T : ℝ => M*(1/T^tailPower P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop hn.ne').const_div_atTop (1:ℝ)).const_mul M
  obtain ⟨T,hT,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (hu.eventually_le_const hε)).exists
  exact ⟨T,hT,fun hx hs ht => (hm hx hT hs ht).trans he⟩

end Hamilton

end HeatRigidity
