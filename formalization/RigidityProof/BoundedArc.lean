module

public import RigidityProof.RayPrices

/-!
## Controlled arcs on a common bounded range and their exact gradient forcing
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

structure BoundedArc (P : Problem g) (S T : ℝ) (x : H g) (u : Input g) (y : Path g) : Prop where
  heat : Heat P T x u y
  states : ∀ t ∈ Icc 0 T, BoundedBy (y t) S
  controls : ∀ᵐ t ∂dt 0 T, ‖u t‖ ≤ S

theorem BoundedArc.initial (h : BoundedArc P S T x u y) : BoundedBy x S := by
  rw [← h.heat.2.2.2.1]; exact h.states _ (left_mem_Icc.mpr h.heat.1)

theorem BoundedArc.last (h : BoundedArc P S T x u y) : BoundedBy (y T) S :=
  h.states _ (right_mem_Icc.mpr h.heat.1)

theorem BoundedArc.mono (h : BoundedArc P S T x u y) (he : S ≤ A) : BoundedArc P A T x u y :=
  ⟨h.heat,fun t ht => (h.states t ht).mono he,h.controls.mono fun _ hr => hr.trans he⟩

theorem BoundedArc.part (h : BoundedArc P S T x u y) (hp : Model P)
    (hs : 0 ≤ s) (ht : s ≤ t) (hl : t ≤ T) :
    BoundedArc P S (t-s) (y s) (offset s u) (offset s y) :=
  ⟨h.heat.part hp.geometry hs ht hl,
    fun r hr => h.states _ (Icc_subset_Icc hs hl (offset_range ht r hr)),
    (dt_offset_zero s t).quasiMeasurePreserving.ae (ae_mono (dt_mono hs hl) h.controls)⟩

theorem BoundedArc.restrict (h : BoundedArc P S T x u y) (hp : Model P)
    (ht : 0 ≤ t) (hl : t ≤ T) : BoundedArc P S t x u y :=
  ⟨h.heat.restrict hp.geometry ht hl,fun _ hr => h.states _ (Icc_subset_Icc_right hl hr),
    ae_mono (dt_mono le_rfl hl) h.controls⟩

theorem BoundedArc.join (h : BoundedArc P S L x u y) (hp : Model P)
    (h' : BoundedArc P S T (y L) v z) :
    BoundedArc P S (L+T) x (joinAt L u v) (joinAt L y z) := by
  refine ⟨h.heat.join h'.heat hp,?_,join_input_le h.heat.1 h'.heat.1 h.controls h'.controls⟩
  intro t ht
  unfold joinAt
  split_ifs with he
  · exact h.states _ ⟨ht.1,he⟩
  exact h'.states _ ⟨sub_nonneg.mpr (le_of_not_ge he),by linarith only [ht.2]⟩

def perturbation (hp : Model P) (u : Input g) (p : Path g) :=
  HeatSelection.force hp.geometry (controlGradient hp.geometry u p)

theorem perturbation_norm (hp : Model P) (u : Input g) (p : Path g) (t : ℝ) :
    ‖perturbation hp u p t‖ = ‖controlGradient hp.geometry u p t‖ :=
  LinearIsometry.norm_map _ _

theorem BoundedArc.gradient (h : BoundedArc P S T x u y) (hp : Model P)
    (hb : ∀ t ∈ Icc 0 T, BoundedBy (p t) A) :
    ∀ᵐ t ∂dt 0 T, ‖perturbation hp u p t‖ ≤ S + A*‖ones g‖ := by
  filter_upwards [h.controls,dt_ae_closed 0 T] with t ht ht'
  rw [perturbation_norm,controlGradient]
  exact (norm_add_le ..).trans (add_le_add ht ((norm_cut_le ..).trans (hb _ ht').norm_le))

end Coercive

end HeatRigidity
