module

public import RigidityProof.BoundedArc

/-!
## The actual distributed control equation as a perturbed signed system
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton

namespace Coercive

variable {W : H g → ℝ} {A B C D S R L T M a d K s t δ μ ε τ η : ℝ}
  {x b c : H g} {hp : Model P} {X Y : ℝ → E g}
  {G y z p q : Path g} {u v : Input g}

theorem BoundedArc.driven (h : BoundedArc P S T x u y) (hp : Model P)
    (ha : LocalAdjoint P T y p) (hb : ∀ t ∈ Icc 0 T, BoundedBy (p t) S)
    (hs : 0 ≤ S) :
    Driven hp (S+S*‖ones g‖) T (phase y p) (perturbation hp u p) := by
  have hh (t) (ht : t ∈ Icc 0 T) : phase y p t ∈ box g S :=
    ⟨h.states t ht,bounded_neg (hb _ ht)⟩
  have hg := force_mem hp.geometry (gradient_mem hp.geometry h.heat.2.1 (ha.continuous h.heat.1))
  have hc : ContinuousOn (phase y p) (Icc 0 T) :=
    h.heat.2.2.1.prodMk (ha.continuous h.heat.1).neg
  obtain ⟨q,j,hq,he⟩ := ha
  refine ⟨fun t ht => box_mono (hh t ht) (le_add_of_nonneg_right (by positivity)),
    hg,h.gradient hp hb,?_,_,_,hq.neg,?_⟩
  · refine ⟨h.heat.1,(dt_memLp (((field_cont hp S).comp hc hh).fst) 2).add hg,
      h.heat.2.2.1,rfl,?_⟩
    intro s hs' ht
    obtain ⟨v,l,F,hv,_,hf⟩ := h.heat.balance hp.geometry hs' ht le_rfl
    refine ⟨v,l,hv,?_⟩
    filter_upwards [hf,dt_ae_closed s T] with r hr hr'
    have hi := hr.1.unique (reaction hp (h.states r (Icc_subset_Icc hs'.le le_rfl hr')))
    have hu := hr.2
    simp only [HeatSelection.force,hi] at hu
    simp only [phase,Hamilton.field,perturbation,HeatSelection.force,controlGradient,map_neg,map_add,
      Switch.inside,← feedbackMap_apply,feedbackMap]
    rw [← hu]
    abel
  filter_upwards [he,dt_ae_closed 0 T] with t ht ht'
  apply Lp.ext
  filter_upwards [ht,field_ae hp (hh t ht').1,Lp.coeFn_neg (p t),Lp.coeFn_neg (q t),
    Lp.coeFn_neg (j t),Lp.coeFn_sub (field hp (phase y p t)).2 (-(j t))] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.neg_apply,h₄,h₆,Pi.sub_apply,h₅,h₂]
  simp only [phase,h₃,Pi.neg_apply]
  linarith only [h₁]

theorem BoundedArc.driven_on (h : BoundedArc P S T x u y) (hp : Model P)
    (ha : Adjoint P T y p) (hb : ∀ t ∈ Icc 0 T, BoundedBy (p t) S)
    (hs : 0 ≤ S) (hr : 0 ≤ R) (hR : R ≤ T) :
    Driven hp (S+S*‖ones g‖) R (phase y p) (perturbation hp u p) :=
  (h.restrict hp hr hR).driven hp (LocalAdjoint.restrict ha.2.2 hR (fun _ _ => rfl))
    (fun _ ht => hb _ (Icc_subset_Icc_right hR ht)) hs

end Coercive

end HeatRigidity
