module

public import RigidityProof.RayNear
public import RigidityProof.CausalArc

/-!
## Shifts, steady comparisons and a uniform state radius for rays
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

theorem Ray.tail (h : Ray hp W S x X) (hw : ValueLimit P W) (hs : 0 ≤ s) :
    Ray hp W S (X s).1 (offset s X) := by
  refine ⟨(h.arc.shift s).mono (fun t ht => add_nonneg hs ht),by rw [offset_zero],
    fun t ht => h.bounded _ (add_nonneg hs ht),?_⟩
  intro T ht
  obtain ⟨u,y,hy,he⟩ := h.prefix_cal (s+T) (add_nonneg hs ht)
  have hi := le_add_of_nonneg_right (a := s) ht
  have hv := hy.part hp hw hs hi le_rfl
  rw [add_sub_cancel_left,he (show s ∈ Icc 0 (s+T) from ⟨hs,hi⟩)] at hv
  exact ⟨_,_,hv,fun r hr => he (show s+r ∈ Icc 0 (s+T) from
    ⟨add_nonneg hs hr.1,add_le_add_right hr.2 _⟩)⟩

theorem Ray.enlarge (h : Ray hp W S x X) (hs : S ≤ R) : Ray hp W R x X :=
  ⟨h.arc,h.initial,fun t ht => box_mono (h.bounded t ht) hs,h.prefix_cal⟩

theorem Ray.half (h : Ray hp W S x X) (hb : b ∈ wells P) :
    Arc 0 (Ici 0) (fun t => X t-label P b)
      (fun t => field hp (X t)-field hp (label P b)) :=
  h.arc.sub (Arc.stationary (steady hp hb))

def covers (b : H g) (X : ℝ → E g) (a : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ‖(X t).1-b‖ ≤ a

def fits (b : H g) (X : ℝ → E g) (a : ℝ) :=
  covers b X a ∧ BoundedBy ((X 0).1-b) a

theorem fits.mono (h : fits b X a) (ha : a ≤ A) : fits b X A :=
  ⟨fun t ht => (h.1 t ht).trans ha,h.2.mono ha⟩

theorem cover_phase (hp : Model P) (S : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : ℝ → E g} {x b : H g} {a : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 ≤ a → covers b X a →
      ∀ t : ℝ, 0 ≤ t → ‖X t-label P b‖ ≤ K*a := by
  obtain ⟨K,hK,h⟩ := future_lip hp (size P S)
  refine ⟨K,hK,?_⟩
  intro X x b a hx hb ha hh t ht
  exact h (Y := fun _ => label P b) ht ha hx.arc (Arc.stationary (steady hp hb))
    fun s hs => ⟨box_mono (hx.bounded _ (ht.trans hs)) (le_max_left ..),
      mem_size hp hb S,hh s (ht.trans hs)⟩

theorem cover_bounds (hp : Model P) (S : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : ℝ → E g} {x b : H g} {a : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 ≤ a → covers b X a →
      ∀ t : ℝ, 0 ≤ t → ‖X t-label P b‖ ≤ K*a ∧
        ‖field hp (X t)-field hp (label P b)‖ ≤ K*a := by
  obtain ⟨K,hK,h⟩ := cover_phase (W := W) hp S
  obtain ⟨M,hM,hm⟩ := field_lip hp (size P S)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K+M*K,hK.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro X x b a hx hb ha hh t ht
  have hi := h hx hb ha hh t ht
  exact ⟨hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha),
    (hm _ (box_mono (hx.bounded _ ht) (le_max_left ..)) _ (mem_size hp hb S)).trans
      ((mul_le_mul_of_nonneg_left hi hM.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK'.le) ha))⟩

end Hamilton

end HeatRigidity
