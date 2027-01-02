module

public import RigidityProof.RelativeOscillation

/-!
## Removing the spatial assumption and contracting relative to the limiting label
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

theorem relative_oscillation (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (_hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {X : ℝ → E g} {x b : H g} {a s t : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 ≤ a → covers b X a →
      T ≤ s → T ≤ t → ‖(X t).1-(X s).1‖ ≤ ε*a := by
  obtain ⟨R,hR,hR',hr⟩ := room_exists hp hw S
  obtain ⟨K,hK,hk⟩ := ray_regular (W := W) hp S
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨T,hT,ho⟩ := room_oscillation hp hw hm h hR' hr (div_pos hε hK')
  refine ⟨1+T,le_add_of_nonneg_right hT.le,?_⟩
  intro X x b a s t hx hb ha hh hs ht
  have h₀ : 0 ≤ s := by linarith
  have h₁ : 0 ≤ t := by linarith
  rcases ha.eq_or_lt with rfl|ha
  · rw [sub_eq_zero.mp (norm_le_zero_iff.mp (hh s h₀)),mul_zero]
    exact hh _ h₁
  have hi : fits b (offset 1 X) (K*a) := by
    refine ⟨fun r hr => (hh (1+r) (by positivity)).trans (le_mul_of_one_le_left ha.le hK),?_⟩
    rw [offset_zero]
    exact (hk hx hb ha.le hh 1 zero_le_one (Or.inl le_rfl)).1
  have hj := ho ((hx.tail hw zero_le_one).enlarge hR) hb (mul_pos hK' ha) hi
    (show T ≤ s-1 by linarith) (show T ≤ t-1 by linarith)
  rwa [offset_end,offset_end,← mul_assoc,div_mul_cancel₀ _ hK'.ne'] at hj

theorem ray_label (h : rayPower hp W) (hS : 0 ≤ S) (hx : Ray hp W S x X) :
    ∃ b ∈ wells P, Tendsto (firstPart X) atTop (𝓝 b) := by
  obtain ⟨A,_,ha⟩ := h _ hS
  obtain ⟨b,hb,he⟩ := ha hx
  have hn : 0 < tailPower P := by unfold tailPower; omega
  have hu : Tendsto (fun T : ℝ => A/(1+T)^tailPower P) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hn.ne').comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_div_atTop _
  refine ⟨b,hb,limit_close tendsto_const_nhds ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      (show ‖(X t).1-b‖ ≤ ‖X t-label P b‖ from le_max_left ..).trans (he _ ht)) hu

theorem ray_contraction (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {X : ℝ → E g} {x b c : H g} {a t : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 ≤ a → covers b X a →
      Tendsto (firstPart X) atTop (𝓝 c) → T ≤ t → ‖(X t).1-c‖ ≤ ε*a := by
  obtain ⟨T,hT,he⟩ := relative_oscillation hp hw hm h hS hε
  refine ⟨T,hT,?_⟩
  intro X x b c a t hx hb ha hi hc ht
  exact le_of_tendsto (hc.const_sub (X t).1).norm ((eventually_ge_atTop T).mono fun s hs =>
    he hx hb ha hi hs ht)

end Hamilton

end HeatRigidity
