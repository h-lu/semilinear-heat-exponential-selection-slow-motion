module

public import RigidityProof.PeakStatic
public import RigidityProof.PhaseVertical

/-!
## A common formulation of the two rigidity problems of Section 4.1
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton Bounds

namespace Hamilton

structure Rest (hp : Model P) (b : H g) (a R : ℝ) (X Y : ℝ → E g) : Prop where
  well : b ∈ wells P
  arc : Arc 0 univ X (force hp b a ∘ X)
  cont : Continuous Y
  same : ∀ t, (X t).1 = (Y t).1
  fixed : ∀ t, Graph 0 (Y t) (-force hp b a (Y t))
  bounded : ∀ t, lift P b a (Y t) ∈ box g R

end Hamilton

namespace WindowPeak.Limit

variable {S a : ℝ} {hp : Model P} {W : ℕ → WindowPeak hp S} {b : H g} {X : ℝ → E g}

theorem static_limit (h : Limit W b a X) (t : ℝ) :
    ∃ z, Tendsto (fun i => (W i).Y₀ t) atTop (𝓝 z) ∧ (X t).1 = z.1 ∧
      Graph 0 z (-Hamilton.force hp b a z) ∧ lift P b a z ∈ box g (size P 0) := by
  obtain ⟨Y,τ,hτ,hy⟩ := h.near_subseq t tendsto_id
  obtain ⟨he,hg,c,hc,hh⟩ := h.near_closed t hτ.tendsto_atTop hy
  have hm : lift P b a Y ∈ box g (size P 0) := hh ▸ mem_size hp hc 0
  refine ⟨Y,?_,he.symm,hg,hm⟩
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨z,ρ,hρ,hz⟩ := h.near_subseq t hσ
  obtain ⟨hi,hu,_⟩ := h.near_closed t (hσ.comp hρ.tendsto_atTop) hz
  have hv := vertical_unique h.well (he.trans hi.symm) hm.1 hg hu
  exact ⟨ρ,hv.symm ▸ hz⟩

theorem rest (h : Limit W b a X) : ∃ Y, Rest hp b a (size P 0) X Y := by
  choose Y hy he hg hm using h.static_limit
  refine ⟨Y,h.well,h.arc,?_,he,hg,hm⟩
  have hc : Continuous (fun t => (Y t).1) := by
    simp_rw [← he]
    exact h.cont.fst
  have hl : ∀ t r, ‖Y t-Y r‖ ≤ (1+d₀ P)*‖(Y t).1-(Y r).1‖ := fun t r =>
    le_of_tendsto_of_tendsto ((hy t).sub (hy r)).norm
      (tendsto_const_nhds.mul ((hy t).fst_nhds.sub (hy r).fst_nhds).norm)
      (Eventually.of_forall fun i => (W i).near_lip t r)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd := (hc.tendsto t).dist (tendsto_const_nhds (x := (Y t).1))
  rw [dist_self] at hd
  have hv := (tendsto_const_nhds (x := 1+d₀ P)).mul hd
  rw [mul_zero] at hv
  exact squeeze_zero (fun _ => dist_nonneg) (fun r => by
    rw [dist_eq_norm,dist_eq_norm]; exact hl r t) hv

end WindowPeak.Limit

end HeatRigidity
