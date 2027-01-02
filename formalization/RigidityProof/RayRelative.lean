module

public import RigidityProof.DrivenWindow

/-!
## Displacement of a general ray relative to its initial state (Section 7.1)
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

theorem relative_state (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : ℝ → E g} {x b : H g}, Ray hp W S x X → b ∈ wells P →
      covers b X (K*‖x-b‖) := by
  obtain ⟨C,hC,hc⟩ := cover_phase (W := W) hp S
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨L,hL,hl⟩ := relative_oscillation hp hw hm h hS (by norm_num : (0:ℝ) < 1/4)
  have hs : 0 ≤ size P S := hS.trans (le_max_left ..)
  obtain ⟨R,δ',_,hR,hδ,hr⟩ := driven_window hp hm hs L (show 0 < 1/(4*C) by positivity)
  obtain ⟨η,hη,he⟩ := ray_near hp hw hm h hS (div_pos hδ hC')
  let B := S*‖ones g‖ + |stateRadius P| * ‖ones g‖
  let K := max 1 (max δ'⁻¹ (B/η))
  have hK : 1 ≤ K := le_max_left ..
  have hk : δ'⁻¹ ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hK' : B/η ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,hK,?_⟩
  intro X x b hx hb
  by_cases hn : η ≤ ‖x-b‖
  · intro t ht
    exact (norm_sub_le ..).trans ((add_le_add (hx.bounded _ ht).1.norm_le
      ((well_bound hp hb).mono (le_abs_self _)).norm_le).trans
        (((div_le_iff₀ hη).mp hK').trans (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hK))))
  let a := amplitude b X
  have ha := hx.amp_nn b
  have hi := hx.covers_all b
  suffices hh : a ≤ K*‖x-b‖ from fun t ht => (hi _ ht).trans hh
  by_contra! hv
  have ha' : 0 < a := lt_of_le_of_lt (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _)) hv
  have had : C*a ≤ δ' := by
    apply (le_div_iff₀' hC').mp
    exact covers.upper (X := X) (b := b) fun t ht =>
      (max_le_iff.mp (he hb hx (le_of_not_ge hn) _ ht)).1
  have he₀ : ‖x-b‖ ≤ δ'*(C*a) :=
    (inv_mul_le_iff₀ hδ).mp (((mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans hv.le).trans
      (le_mul_of_one_le_left ha hC))
  have hR' := zero_lt_one.trans_le hR
  have hs' := mul_pos hC' ha'
  have hu := hr ((hx.driven hS hR').enlarge (le_max_left ..)) (steady_driven hp hb hS hR') hb
    hs' had (fun t ht => hc hx hb ha hi t ht.1) (fun t _ => by simpa using hs'.le)
    (by rw [hx.initial];exact he₀) (by simp only [Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,integral_zero]; positivity)
  have hh (t) (ht : t ∈ Icc 0 L) : ‖(X t).1-b‖ ≤ a/4 :=
    (hu t ht).trans_eq (by field_simp)
  have hj : covers b X (a/2) := by
    intro t ht
    rcases le_total t L with ht'|ht'
    · exact (hh t ⟨ht,ht'⟩).trans (by linarith only [ha'])
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X L).1 _).trans
      ((add_le_add (hl hx hb ha hi le_rfl ht') (hh L (right_mem_Icc.mpr
        (zero_le_one.trans hL)))).trans_eq (by change _*a+_=_;ring))
  exact (half_lt_self ha').not_ge hj.upper

end Hamilton

end HeatRigidity
