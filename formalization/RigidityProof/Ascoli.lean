module

public import RigidityProof.SlowCost

/-!
## A tail version of HeatProof.CompactPaths.path_subseq
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open scoped Pointwise
variable {M : Set (H g)} {x : ℕ → H g} {η : ℕ → ℝ} {f : ℕ → Path g}

theorem compact_near (hm : IsCompact M) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ n, ∃ b ∈ M, ‖x n-b‖ ≤ η n) : ∃ K, IsCompact K ∧ ∀ n, x n ∈ K := by
  choose b hb he using hx
  have ht : Tendsto (x-b) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) he hη)
  exact ⟨_,ht.isCompact_insert_range.add hm,fun n =>
    ⟨(x-b) n,Or.inr (mem_range_self n),b n,hb n,sub_add_cancel _ _⟩⟩

def equiAfter (f : ℕ → Path g) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    dist s t < δ → ∀ n ≥ N, dist (f n s) (f n t) < ε

theorem equi_zero (hc : ∀ n, ContinuousOn (f n) (Icc 0 1)) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (h : equiAfter f ε N) : equiAfter f ε 0 := by
  induction N with
  | zero => exact h
  | succ N ih =>
    apply ih
    obtain ⟨δ,hδ,hh⟩ := h
    obtain ⟨r,hr,he⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc N)) ε hε
    refine ⟨min δ r,lt_min hδ hr,fun s hs t ht hst n hn => ?_⟩
    rcases hn.eq_or_lt with h|h
    · subst n
      exact he s hs t ht (lt_min_iff.mp hst).2
    exact hh s hs t ht (lt_min_iff.mp hst).1 n h

theorem near_ascoli (hm : IsCompact M) (hη : Tendsto η atTop (𝓝 0))
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 1))
    (hx : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, ∃ b ∈ M, ‖f n t-b‖ ≤ η n)
    (he : ∀ ε : ℝ, 0 < ε → ∃ N, equiAfter f ε N) :
    ∃ z : Path g, ContinuousOn z (Icc 0 1) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (f ∘ σ) z atTop (Icc 0 1) := by
  refine path_subseq zero_le_one f hc ?_ (fun t ht => compact_near hm hη (fun n => hx n t ht))
  intro ε hε
  obtain ⟨N,h⟩ := he ε hε
  obtain ⟨δ,hδ,hi⟩ := equi_zero hc hε h
  exact ⟨δ,hδ,fun s hs t ht hst n => hi s hs t ht hst n (Nat.zero_le n)⟩

theorem modulus_equi {A B : ℕ → ℝ} {modulus : ℝ → ℝ} (hA : Tendsto A atTop (𝓝 0))
    (hB : Tendsto B atTop (𝓝 0)) (hc : ContinuousAt modulus 0) (h₀ : modulus 0 = 0)
    (hm : Monotone modulus) (hf : ∀ n s t, dist (f n s) (f n t) ≤ A n + modulus (dist s t + B n))
    (ε : ℝ) (hε : 0 < ε) : ∃ N, equiAfter f ε N := by
  have hh := hc.tendsto
  rw [h₀] at hh
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((hh.mono_left nhdsWithin_le_nhds).eventually_lt_const (half_pos hε))).exists
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((hA.eventually_lt_const (half_pos hε)).and
    (hB.eventually_lt_const (half_pos hr)))
  refine ⟨N,r/2,half_pos hr,fun s _ t _ hst n h => ?_⟩
  have hi := hm (show dist s t + B n ≤ r by linarith only [hst,(hn n h).2])
  linarith only [hf n s t,hi,(hn n h).1,he]

end HeatRigidity
