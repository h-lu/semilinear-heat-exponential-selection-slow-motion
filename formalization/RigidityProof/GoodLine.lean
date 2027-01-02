module

public import RigidityProof.GridLimit

/-!
## A real translate with polynomial resolvent bound, uniform over all wells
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

open Hamilton Interpolation

theorem cx_frame_bound (hp : Model P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b ∈ wells P, ∀ x, ‖cx (V hp b) x‖ ≤ K*‖x‖ := by
  obtain ⟨K,hK,h⟩ := uniform_frame hp
  exact ⟨K,hK,fun b hb => by rw [V_eq hp hb]; exact h _ _ _ (steadyTriple hp hb) _⟩

theorem good_line (hp : Model P) :
    ∃ L₀ C : ℝ, 1 ≤ L₀ ∧ 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∀ b ∈ wells P,
      ∃ σ ∈ Icc 0 (((multiplicity P:ℝ)+1)/L),
        lower (V hp b) σ (C * L^multiplicity P) := by
  let n := multiplicity P
  by_contra! hn
  have hh (i : ℕ) : 1 ≤ (i:ℝ)+((n:ℝ)+1) := by
    linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) n]
  choose D hd B hb h using fun i => hn _ (mesh i)⁻¹ (hh i) (inv_pos.mpr (mesh_pos i))
  have hD : Tendsto D atTop atTop := tendsto_atTop_mono hd
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hl (i) := zero_lt_one.trans_le ((hh i).trans (hd i))
  choose A X Y he hx hy using fun i (j : Fin (n+1)) =>
    fail_unit hp.geometry n (hl i) (mesh_pos i) (h i _ (shiftAt_mem (hl i) j))
  obtain ⟨K,hK,hk⟩ := cx_frame_bound hp
  obtain ⟨b,hb',σ,hσ,hv⟩ := hp.wells_compact.tendsto_subseq hb
  obtain ⟨F,hf,hf'⟩ := root_projection hp hb'
  have hu := (V_cont hp b hb').tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hv,Eventually.of_forall fun i => hb (σ i)⟩)
  exact no_bad_grid (A := A ∘ σ) (X := X ∘ σ) (Y := Y ∘ σ) hp.geometry hK hf hf' hu
    (fun i => hk _ (hb _)) (hD.comp hσ.tendsto_atTop)
    (fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hd _))
    (mesh_tendsto.comp hσ.tendsto_atTop) (fun i => ⟨(mesh_pos _).le,mesh_le _⟩)
    (fun i => hx _) (fun i => hy _) (fun i => he _)

end Axis

end HeatRigidity
