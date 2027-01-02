module

public import RigidityProof.RelativeField

/-!
## Mild initial data and a signed backward equation on a finite interval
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

/-- The forward heat equation has an additional distributed forcing G.
Only the backward component is required to have derivatives up to zero. -/
structure Driven (hp : Model P) (S R : ℝ) (X : ℝ → E g) (G : Path g) : Prop where
  bounded : ∀ t ∈ Icc 0 R, X t ∈ box g S
  force : MemLp G 2 (dt 0 R)
  size : ∀ᵐ t ∂dt 0 R, ‖G t‖ ≤ S
  heat : LinearHeat R (X 0).1 (fun t => (field hp (X t)).1+G t) (firstPart X)
  back : ∃ q j, Derivatives 0 R (lastPart X) q j ∧
    ∀ᵐ t ∂dt 0 R, q t = (field hp (X t)).2 - j t

theorem Driven.cont (h : Driven hp S R X G) : ContinuousOn X (Icc 0 R) := by
  obtain ⟨q,j,hq,_⟩ := h.back
  exact h.heat.continuous.prodMk (hq.primitive.continuous h.heat.nonneg)

theorem Driven.enlarge (h : Driven hp S R X G) (hS : S ≤ A) : Driven hp A R X G :=
  ⟨fun t ht => box_mono (h.bounded t ht) hS,h.force,h.size.mono fun _ ht =>
    ht.trans hS,h.heat,h.back⟩

theorem driven_arc (hS : 0 ≤ S) (hR : 0 < R) (h : Arc 0 (Ici 0) X (field hp ∘ X))
    (hb : ∀ t, 0 ≤ t → X t ∈ box g S) : Driven hp S R X 0 := by
  have hf := h.forward hp.geometry Icc_subset_Ici_self hR.le
  obtain ⟨q,j,hq,hh⟩ := h.strong_right hp.geometry Icc_subset_Ici_self hR (lt_add_one R)
  refine ⟨fun t ht => hb _ ht.1,MemLp.zero,Eventually.of_forall (fun t => by simpa using hS),?_,
    q,j,hq,?_⟩
  · have he : total 0 X (field hp ∘ X) = field hp ∘ X :=
      funext fun t => by simp [total]
    have ho (f : Path g) : offset 0 f = f := funext fun t => by simp [offset]
    rw [sub_zero,he,ho,ho] at hf
    simpa only [Pi.zero_apply,add_zero] using! hf
  simpa only [total,zero_apply,zero_add,add_zero,Function.comp_apply] using hh

theorem Ray.driven (h : Ray hp W S x X) (hS : 0 ≤ S) (hR : 0 < R) :
    Driven hp S R X 0 := driven_arc hS hR h.arc h.bounded

theorem steady_driven (hp : Model P) (hb : b ∈ wells P) (hS : 0 ≤ S) (hR : 0 < R) :
    Driven hp (size P S) R (fun _ => label P b) 0 :=
  driven_arc (hS.trans (le_max_left ..)) hR (Arc.stationary (steady hp hb))
    (fun _ _ => mem_size hp hb S)

theorem Driven.taylor (h : Driven hp S R X G) (b : H g) :
    ContinuousOn (nonlinear hp b X) (Icc 0 R) :=
  (((field_cont hp S).comp h.cont h.bounded).sub continuousOn_const).sub
    ((V hp b).continuous.comp_continuousOn (h.cont.sub continuousOn_const))

end Hamilton

end HeatRigidity
