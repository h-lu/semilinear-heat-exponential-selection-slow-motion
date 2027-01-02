module

public import RigidityProof.ChainAlgebra

/-!
## The span of all imaginary chains contains every predecessor at any imaginary frequency
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral

namespace Axis

variable {U : Mat g} {x y z w : CPair g} {s t : ℂ} {ν μ : ℝ} {b : H g} {hp : Model P}

theorem other_preimage (hg : Allowed g) (hne : point ν ≠ point μ)
    (h : Chain U (point ν) x) :
    ∃ z ∈ roots U, Shifted U (point μ) z x := by
  induction h with
  | zero => exact ⟨0,(roots U).zero_mem,shifted_zero hg _ _⟩
  | @next a c he hc ih =>
    obtain ⟨z,hz,he'⟩ := ih
    let d := point ν-point μ
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hh : Shifted U (point μ) a (c+d • a) := shift_change he
    have hv := shifted_smul hg (shifted_sub hg hh he') d⁻¹
    rw [add_sub_cancel_left,inv_smul_smul₀ hd] at hv
    exact ⟨_,(roots U).smul_mem _ ((roots U).sub_mem (Chain.next he hc).mem hz),hv⟩

theorem split_image (hg : Allowed g) (ν : ℝ) (h : y ∈ roots U) :
    ∃ z ∈ roots U, ∃ w, Chain U (point ν) w ∧ Shifted U (point ν) z (y-w) := by
  unfold roots at h
  refine Submodule.span_induction (p := fun y _ =>
    ∃ z ∈ roots U, ∃ w, Chain U (point ν) w ∧ Shifted U (point ν) z (y-w)) ?_ ?_ ?_ ?_ h
  · rintro y ⟨μ,hμ⟩
    by_cases he : point μ = point ν
    · rw [he] at hμ
      exact ⟨0,(roots U).zero_mem,y,hμ,by rw [sub_self]; exact shifted_zero hg _ _⟩
    obtain ⟨z,hz,hz'⟩ := other_preimage hg he hμ
    exact ⟨z,hz,0,.zero,by rwa [sub_zero]⟩
  · exact ⟨0,(roots U).zero_mem,0,.zero,by rw [sub_zero]; exact shifted_zero hg _ _⟩
  · rintro a b _ _ ⟨z,hz,w,hw,he⟩ ⟨z',hz',w',hw',he'⟩
    exact ⟨_,(roots U).add_mem hz hz',_,Chain.add hg hw hw',by
      rw [add_sub_add_comm]; exact shifted_add hg he he'⟩
  rintro c a _ ⟨z,hz,w,hw,he⟩
  exact ⟨_,(roots U).smul_mem c hz,_,Chain.smul hg hw c,by
    rw [← smul_sub]; exact shifted_smul hg he _⟩

theorem roots_preimage (hg : Allowed g) (h : Shifted U (point ν) x y) (hy : y ∈ roots U) :
    x ∈ roots U := by
  obtain ⟨z,hz,w,hw,he⟩ := split_image hg ν hy
  have hi := shifted_sub hg h he
  rw [sub_sub_cancel] at hi
  simpa only [sub_add_cancel] using (roots U).add_mem (Chain.next hi hw).mem hz

end Axis

end HeatRigidity
