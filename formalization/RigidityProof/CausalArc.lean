module

public import RigidityProof.CausalEstimate

/-!
## Passing from the signed arc to the open-loop estimate with the original adjoint sign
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

open Switch Switch.Spectral Hamilton Axis

variable {X Z : ℝ → E g} {R A : ℝ}

theorem arc_piece (hg : Allowed g) (hR : 0 < R)
    (ha : Arc (frame hg J) (Ici 0) X Z) (hx : (X 0).1 = 0) :
    Piece hg J 0 R (firstPart X) (-lastPart X) (feedback hg (-lastPart X))
      (firstPart Z) (lastPart Z) := by
  have hi : Icc (0:ℝ) R ⊆ Ici 0 := Icc_subset_Ici_self
  have hf := ha.forward hg hi hR.le
  rw [sub_zero,hx,show ∀ f : Path g, offset 0 f = f from
    fun f => funext fun t => by simp [offset],show ∀ f : Path g, offset 0 f = f from
    fun f => funext fun t => by simp [offset]] at hf
  obtain ⟨v,l,hv,he⟩ := hf.zero_strong hg
  obtain ⟨q,j,hq,hh⟩ := ha.strong_right hg Icc_subset_Ici_self hR (lt_add_one R)
  have hc : ContinuousOn (-lastPart X) (Icc 0 R) := (ha.cont.mono hi).snd.neg
  let B : H g →L[ℝ] U g := cut (du_le_dx hg)
  refine ⟨hR.le,dt_memLp (B.continuous.comp_continuousOn hc).neg 2,
    dt_memLp (ha.force.mono hi).fst 2,dt_memLp (ha.force.mono hi).snd 2,
    ⟨v,l,hv,?_⟩,⟨_,_,hq.neg,?_⟩⟩
  · filter_upwards [he] with t ht
    rw [ht]
    simp only [total,frame,blocks_apply,Prod.fst_add,firstPart,feedback,lastPart,
      Pi.neg_apply,map_neg,neg_neg,Switch.inside,← feedbackMap_apply,feedbackMap]
    abel
  filter_upwards [hh] with t ht
  simp only [total,frame,blocks_apply,Prod.snd_add] at ht
  simp only [Pi.neg_apply,neg_neg,map_neg,ht,lastPart,firstPart]
  abel

theorem approx_arc (hp : Model P) (hb : b ∈ wells P) (hR : 0 < R)
    (ha : Arc (V hp b) (Ici 0) X Z)
    (hx : (X 0).1 = 0) (h : ∀ t ∈ Icc 0 R, ‖X t‖ ≤ A)
    (he : ∀ t ∈ Icc 0 R, ‖Z t‖ ≤ A/R^2) :
    Approx hp.geometry (jet hp b hb) R A (firstPart X) (-lastPart X) := by
  rw [V_eq hp hb] at ha
  refine ⟨hx,fun t ht => ?_,_,_,arc_piece hp.geometry hR ha hx,?_⟩
  · rw [Pi.neg_apply,norm_neg]
    exact max_le_iff.mp (h t ht)
  have hu := pair_integrable (T := R) (dt_memLp (ha.force.mono Icc_subset_Ici_self).fst 2)
    (dt_memLp (ha.force.mono Icc_subset_Ici_self).snd 2)
  refine (integral_mono_ae hu (integrable_const (2*(A/R^2)^2)) ?_).trans_eq ?_
  · filter_upwards [dt_ae_closed 0 R] with t ht
    rw [two_mul]
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (he t ht)
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  rw [integral_const,dt_univ hR.le,sub_zero,smul_eq_mul]
  field_simp

end Variation

end HeatRigidity
