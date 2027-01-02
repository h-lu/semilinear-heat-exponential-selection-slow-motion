module

public import RigidityProof.Definitions

/-!
## Counting generalized eigenspaces by a finite cover

For a bounded operator T, enlarge an invariant span whenever there is a new
root in the quotient. A new direction consumes one point of a fixed cover of
the image of the unit sphere. Repeated eigenvalues are included.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace RootPacking

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {T : E →L[ℂ] E} {V : Submodule ℂ E}

def Invariant (T : E →L[ℂ] E) (V : Submodule ℂ E) := ∀ x ∈ V, T x ∈ V

def Full (r : ℝ) (T : E →L[ℂ] E) (V : Submodule ℂ E) :=
  ∀ (x : E) (z : ℂ), r ≤ ‖z‖ → T x - z • x ∈ V → x ∈ V

theorem next_vector (hr : 0 < r) (hV : Invariant T V) (hc : IsClosed (V : Set E))
    (h : ¬Full r T V) :
    ∃ y : E, ‖y‖ = 1 ∧ (∀ w ∈ V, r/2 ≤ dist (T y) w) ∧
      ∃ z : ℂ, T y - z • y ∈ V := by
  unfold Full at h
  push Not at h
  obtain ⟨x,z,hz,he,hx⟩ := h
  obtain ⟨y,hy,hsep,a,v,hv,eq⟩ := span_separate V hc hx
  have ht : T y - z • y ∈ V := by
    rw [eq,map_smul,map_sub,smul_comm z,← smul_sub,smul_sub z,sub_sub_sub_comm]
    exact V.smul_mem _ (V.sub_mem he (V.sub_mem (hV _ hv) (V.smul_mem _ hv)))
  refine ⟨y,hy,fun w hw => ?_,z,ht⟩
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hr.trans_le hz).ne'
  have hs := hsep _ (V.smul_mem z⁻¹ (V.sub_mem hw ht))
  have h₁ := mul_le_mul hz hs (by norm_num) (norm_nonneg _)
  rw [← norm_smul,smul_sub,smul_inv_smul₀ hn,
    show z • y - (w - (T y - z • y)) = T y - w by abel,← dist_eq_norm] at h₁
  simpa only [mul_one_div] using h₁

theorem enlarge {S : Finset E} {y : E}
    (hV : Invariant T (Submodule.span ℂ (S : Set E)))
    (h : ∃ z : ℂ, T y - z • y ∈ Submodule.span ℂ (S : Set E)) :
    Invariant T (Submodule.span ℂ (↑(insert y S) : Set E)) := by
  let U := Submodule.span ℂ (↑(insert y S) : Set E)
  have hi : Submodule.span ℂ (S : Set E) ≤ U :=
    Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  have hy : y ∈ U := Submodule.subset_span (Finset.mem_insert_self _ _)
  obtain ⟨z,hz⟩ := h
  have ht : T y ∈ U := by
    simpa only [sub_add_cancel] using U.add_mem (hi hz) (U.smul_mem z hy)
  intro x hx
  refine Submodule.span_induction (p := fun v _ => T v ∈ U) ?_ ?_ ?_ ?_ hx
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact ht
    exact hi (hV _ (Submodule.subset_span h))
  · rw [map_zero]; exact U.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]; exact U.add_mem ha hb
  intro c x _ hh
  rw [map_smul]; exact U.smul_mem _ hh

theorem finite_completion (hr : 0 < r) (F S : Finset E)
    (hV : Invariant T (Submodule.span ℂ (S : Set E)))
    (hf : ∀ y : E, ‖y‖ = 1 → (∀ w ∈ Submodule.span ℂ (S : Set E), r/2 ≤ dist (T y) w) →
      ∃ c ∈ F, dist (T y) c < r/4) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ S.card + F.card ∧
      Invariant T V ∧ Full r T V := by
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    let V := Submodule.span ℂ (S : Set E)
    have hfin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet S)
    by_cases h : Full r T V
    · exact ⟨V,hfin,(finrank_span_finset_le_card S).trans (Nat.le_add_right _ _),hV,h⟩
    obtain ⟨y,hy,hd,he⟩ := next_vector hr hV V.isClosed_of_finiteDimensional h
    obtain ⟨c,hc,hl⟩ := hf _ hy hd
    have hu := enlarge hV he
    let U := Submodule.span ℂ (↑(insert y S) : Set E)
    have hi : V ≤ U :=
      Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have ht : T y ∈ U := hu _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    have h' (z : E) (hz : ‖z‖ = 1) (hs : ∀ w ∈ U, r/2 ≤ dist (T z) w) :
        ∃ d ∈ F.erase c, dist (T z) d < r/4 := by
      obtain ⟨d,hd,hz'⟩ := hf _ hz (fun w hw => hs w (hi hw))
      refine ⟨d,Finset.mem_erase.mpr ⟨?_,hd⟩,hz'⟩
      intro heq
      subst d
      linarith only [hs _ ht,dist_triangle_right (T z) (T y) c,hl,hz']
    obtain ⟨W,hw,hn,ht,hfull⟩ := ih (F.erase c) (Finset.erase_ssubset hc) _ hu h'
    rw [Finset.card_erase_of_mem hc] at hn
    refine ⟨W,hw,?_,ht,hfull⟩
    have := Finset.card_pos.mpr ⟨c,hc⟩
    have := Finset.card_insert_le y S
    omega

/-- One bound for every operator with the indicated common compact envelope. -/
theorem uniform (K : Set E) (hk : IsCompact K) (hr : 0 < r) :
    ∃ n : ℕ, ∀ T : E →L[ℂ] E, (∀ y, ‖y‖ = 1 → T y ∈ K) →
      ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ n ∧
        Invariant T V ∧ Full r T V := by
  obtain ⟨F,_,hF,hc⟩ := hk.finite_cover_balls (show 0 < r/4 by positivity)
  refine ⟨hF.toFinset.card,fun T hT => ?_⟩
  have hV : Invariant T (Submodule.span ℂ ((∅ : Finset E) : Set E)) := by
    simp [Invariant]
  have h := finite_completion hr hF.toFinset ∅ hV (by
    intro y hy _
    obtain ⟨c,hs⟩ := mem_iUnion.mp (hc (hT y hy))
    obtain ⟨hmem,hd⟩ := mem_iUnion.mp hs
    exact ⟨c,hF.mem_toFinset.mpr hmem,hd⟩)
  simpa only [Finset.card_empty,zero_add] using h

end RootPacking

end HeatRigidity
