module

public import RigidityProof.ShiftCompact

/-!
## A nonzero limit would give an extra independent imaginary direction
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral
open Finset

namespace Axis

variable {n : ℕ} {K ε L : ℝ} {U : Mat g} {s a : Fin (n+1) → ℂ}
    {X Y : Fin (n+1) → CPair g} {F : CMat g}

theorem no_system {V : ℕ → Mat g} {D : ℕ → Fin (n+1) → ℂ}
    {Z W : ℕ → Finset (Fin (n+1)) → CPair g} {ν : Fin (n+1) → ℝ}
    (hg : Allowed g) (hK : 0 ≤ K) (hf : ∀ x ∈ roots U, F x = x)
    (hv : Tendsto V atTop (𝓝 U))
    (hV : ∀ i x, ‖cx (V i) x‖ ≤ K*‖x‖)
    (hD : ∀ i j, ‖D i j‖ ≤ K)
    (hd : ∀ j, Tendsto (fun i => D i j) atTop (𝓝 (point (ν j))))
    (hw : Tendsto W atTop (𝓝 0))
    (he : ∀ i, F (Z i ∅) = 0) (hz : ∀ i, Z i univ = 0)
    (hn : ∀ i, ‖Z i‖ = 1)
    (hh : ∀ i J j, j ∉ J → Shifted (V i) (D i j) (Z i J) (Z i (insert j J)+W i J)) :
    False := by
  obtain ⟨A,hA,ha,h⟩ := shift_set hg hK 2
  let B := {z : Finset (Fin (n+1)) → CPair g | ∀ J, z J ∈ A}
  have hb : IsCompact B := isCompact_pi_infinite (fun _ => hA)
  have hi (i J) : ‖Z i J‖ ≤ 1 := (norm_le_pi_norm (Z i) J).trans_eq (hn i)
  have hu : ∀ᶠ i in atTop, Z i ∈ B := by
    filter_upwards [hw.norm.eventually_le_const (by simp : ‖(0 : Finset (Fin (n+1)) → CPair g)‖ < 1)]
      with i ht J
    by_cases hj : J = Finset.univ
    · rwa [hj,hz]
    rw [Finset.eq_univ_iff_forall] at hj
    push Not at hj
    obtain ⟨j,hj⟩ := hj
    exact h (hV i) (hD i j) (hi i J)
      ((norm_add_le _ _).trans (by linarith only [hi i (insert j J),norm_le_pi_norm (W i) J,ht]))
      (hh i J j hj)
  obtain ⟨z,_,σ,hσ,hl⟩ := hb.tendsto_subseq' hu.frequently
  have hs := hσ.tendsto_atTop
  have hlim (J) := tendsto_pi_nhds.mp hl J
  have hn' : ‖z‖ = 1 := tendsto_nhds_unique hl.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hn (σ i)).symm))
  have h₀ : F (z ∅) = 0 := tendsto_nhds_unique
    (F.continuous.continuousAt.tendsto.comp (hlim ∅))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he (σ i)).symm))
  have h₁ : z univ = 0 := tendsto_nhds_unique (hlim univ)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hz (σ i)).symm))
  have h₂ : z = 0 := by
    apply triangular_zero (ν := ν) hg hf h₀ h₁
    intro J j hj
    have ht := (hlim (insert j J)).add (tendsto_pi_nhds.mp (hw.comp hs) J)
    rw [Pi.zero_apply,add_zero] at ht
    exact shifted_limit hg (hv.comp hs) ((hd j).comp hs) (hlim J) ht (fun i => hh (σ i) J j hj)
  simp [h₂] at hn'

end Axis

end HeatRigidity
