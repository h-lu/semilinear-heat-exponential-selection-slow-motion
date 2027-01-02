module

public import RigidityProof.ParallelLines

/-!
## Vanishing residuals of order little-o of L⁻ᴺ are impossible on the entire grid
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

variable {n : ℕ} {K ε L : ℝ} {U : Mat g} {s a : Fin (n+1) → ℂ}
    {X Y : Fin (n+1) → CPair g} {F : CMat g}

theorem no_bad_grid {V : ℕ → Mat g} {D E : ℕ → ℝ} {A : ℕ → Fin (n+1) → ℝ}
    {X Y : ℕ → Fin (n+1) → CPair g}
    (hg : Allowed g) (hK : 0 ≤ K) (hf : ∀ x ∈ roots U, F x = x)
    (hf' : ∀ v : Fin (n+1) → CPair g, ∃ a : Fin (n+1) → ℂ,
        (∃ i, a i ≠ 0) ∧ F (∑ i, a i • v i) = 0)
    (hv : Tendsto V atTop (𝓝 U)) (hV : ∀ i x, ‖cx (V i) x‖ ≤ K*‖x‖)
    (hD : Tendsto D atTop atTop) (hd : ∀ i, (n:ℝ)+1 ≤ D i)
    (hE : Tendsto E atTop (𝓝 0)) (hε : ∀ i, E i ∈ Icc 0 1)
    (hx : ∀ i j, ‖X i j‖ = 1) (hy : ∀ i j, ‖Y i j‖ ≤ E i/(D i)^n)
    (h : ∀ i j, Shifted (V i) (nodes (D i) (A i) j) (X i j) (Y i j)) : False := by
  have hl (i) : 1 ≤ D i := (le_add_of_nonneg_left (by positivity)).trans (hd i)
  have ht (i) := zero_lt_one.trans_le (hl i)
  have hh (i j) := nodes_bound (hd i) (hV i) (hx i) (fun j =>
    (hy i j).trans (div_le_self (hε i).1 (one_le_pow₀ (hl i)) |>.trans (hε i).2)) (h i) j
  have hk : 1 ≤ K+3 := by linarith
  choose a ha he using fun i => hf' (X i)
  choose Z W hz hz' hu hu' hw hm using fun i =>
    normalized_system hg (ht i) (hε i).1 hk (fun j => (hh i j).2)
      (nodes_dist (ht i) (A i)) (hx i) (hy i) (h i) (ha i) (he i)
  have hn (i) : ‖Z i‖ = 1 := by
    obtain ⟨J,hJ⟩ := hu' i
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (hu i))
      (hJ.symm.trans_le (norm_le_pi_norm (Z i) J))
  have hw' : Tendsto W atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ha := hE.const_mul (errorConstant n (K+3))
    rw [mul_zero] at ha
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ha
    have hh' := (hε i).1
    exact (pi_norm_le_iff_of_nonneg (by unfold errorConstant; positivity)).mpr (hw i)
  have hc : IsCompact {v : Fin (n+1) → ℝ | ∀ j, v j ∈ Icc (-(K+2)) (K+2)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨ν,_,σ,hσ,hν⟩ := hc.tendsto_subseq (x := A) (fun i j => abs_le.mp (hh i j).1)
  have hs := hσ.tendsto_atTop
  refine no_system (D := fun i => nodes (D (σ i)) (A (σ i))) (Z := Z ∘ σ)
    (ν := ν) hg (zero_le_one.trans hk) hf (hv.comp hs)
    (fun i x => (hV _ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun i j => (hh _ _).2) ?_ (hw'.comp hs) (fun i => hz _) (fun i => hz' _)
    (fun i => hn _) (fun i => hm _)
  intro j
  have hl' := ((hD.comp hs).const_div_atTop ((j.val:ℝ)+1)).ofReal
  have hr := (tendsto_pi_nhds.mp hν j).ofReal.const_mul Complex.I
  simpa only [Complex.ofReal_zero,zero_add] using! hl'.add hr

end Axis

end HeatRigidity
