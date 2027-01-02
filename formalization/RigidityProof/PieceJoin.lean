module

public import RigidityProof.StrongJoin

/-!
## Joining the two open-loop segments and their residual bounds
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

variable {x' p' f' h' : Path g} {u' : Input g} {A B : ℝ}

theorem Piece.join (ha : Piece hg J s 0 x p u f h)
    (hb : Piece hg J 0 T x' p' u' f' h') (hx : x 0 = x' 0) (hp : p 0 = p' 0) :
    Piece hg J s T (joinAt 0 x x') (joinAt 0 p p') (joinAt 0 u u')
      (joinAt 0 f f') (joinAt 0 h h') := by
  have hs := ha.order
  have ht := hb.order
  refine ⟨hs.trans ht,mem_join hs ht ha.control hb.control,
    mem_join hs ht ha.forward hb.forward,mem_join hs ht ha.backward hb.backward,?_,?_⟩
  · obtain ⟨v,l,hw,he⟩ := ha.state
    obtain ⟨v',l',hw',he'⟩ := hb.state
    refine ⟨_,_,join_deriv hs ht hx hw hw',?_⟩
    rw [← dt_add hs ht,ae_add_measure_iff]
    constructor
    · filter_upwards [he,dt_ae s 0] with t he ht
      simpa only [joinAt,ite_eq_left ht.2.le] using he
    filter_upwards [he',dt_ae 0 T] with t he ht
    simpa only [joinAt,ite_eq_right ht.1.not_ge,sub_zero] using he
  obtain ⟨q,j,hw,he⟩ := ha.dual
  obtain ⟨q',j',hw',he'⟩ := hb.dual
  refine ⟨_,_,join_deriv hs ht hp hw hw',?_⟩
  rw [← dt_add hs ht,ae_add_measure_iff]
  constructor
  · filter_upwards [he,dt_ae s 0] with t he ht
    simpa only [joinAt,ite_eq_left ht.2.le] using he
  filter_upwards [he',dt_ae 0 T] with t he ht
  simpa only [joinAt,ite_eq_right ht.1.not_ge,sub_zero] using he

def Small (hg : Allowed g) (s T B : ℝ) (x p : Path g) (u : Input g) (f h : Path g) : Prop :=
  ∃ H : ℝ → ℝ, Integrable H (dt s T) ∧ (∫ t, H t ∂dt s T) ≤ B ∧
    ∀ᵐ t ∂dt s T, pairSq (f t) (h t) ≤ H t ∧ work hg (u t) (x t) (p t) (f t) (h t) ≤ H t

theorem Small.join (ha : Small hg s 0 A x p u f h)
    (hb : Small hg 0 T B x' p' u' f' h') (hs : s ≤ 0) (ht : 0 ≤ T) :
    Small hg s T (A+B) (joinAt 0 x x') (joinAt 0 p p') (joinAt 0 u u')
      (joinAt 0 f f') (joinAt 0 h h') := by
  obtain ⟨H,hH,hA,he⟩ := ha
  obtain ⟨G,hG,hB,he'⟩ := hb
  have hi : Integrable (joinAt 0 H G) (dt s T) := by
    rw [← dt_add hs ht]
    exact (hH.congr left_ae.symm).add_measure (hG.congr right_ae.symm)
  refine ⟨_,hi,?_,?_⟩
  · rw [← dt_integral_add hs ht hi,integral_congr_ae (left_ae (a := H) (b := G)),
      integral_congr_ae (right_ae (a := H) (b := G))]
    exact add_le_add hA hB
  rw [← dt_add hs ht,ae_add_measure_iff]
  constructor
  · filter_upwards [he,dt_ae s 0] with t he ht
    simpa only [joinAt,ite_eq_left ht.2.le] using he
  filter_upwards [he',dt_ae 0 T] with t he ht'
  simpa only [joinAt,ite_eq_right ht'.1.not_ge,sub_zero] using he

end Variation

end HeatRigidity
