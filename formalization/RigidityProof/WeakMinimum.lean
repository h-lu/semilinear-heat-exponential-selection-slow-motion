module

public import RigidityProof.Definitions

/-!
## Minima on a weakly sequentially compact set of increments

The lower inequality allows weakly varying increments. Only the upper inequality
requires a fixed competitor. Both properties survive uniform truncation.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {X E : Type} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : X → E → ℝ}

def WeakCompact (K : Set E) :=
  K.Nonempty ∧ ∀ v : ℕ → E, (∀ n, v n ∈ K) →
    ∃ w ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧ WeakLimit (v ∘ σ) w

structure RegularCost (K : Set E) (F : X → E → ℝ) : Prop where
  lower : ∀ x, BddBelow (F x '' K)
  lsc : ∀ (x : X) (w : E), w ∈ K → ∀ (z : ℕ → X) (v : ℕ → E),
    Tendsto z atTop (𝓝 x) → (∀ n, v n ∈ K) → WeakLimit v w →
    ∀ r < F x w, ∀ᶠ n in atTop, r < F (z n) (v n)
  usc : ∀ (x : X) (w : E), w ∈ K → ∀ (z : ℕ → X),
    Tendsto z atTop (𝓝 x) → ∀ r > F x w, ∀ᶠ n in atTop, F (z n) w < r

theorem RegularCost.attained (h : RegularCost K F) (hk : WeakCompact K) (x : X) :
    ∃ w ∈ K, F x w = sInf (F x '' K) := by
  obtain ⟨a,_,ha,hh⟩ := exists_seq_tendsto_sInf (hk.1.image (F x)) (h.lower x)
  choose v hv he using hh
  obtain ⟨w,hw,σ,hs,hv'⟩ := hk.2 v hv
  refine ⟨w,hw,le_antisymm ?_ (csInf_le (h.lower x) ⟨w,hw,rfl⟩)⟩
  by_contra! ht
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  have hl := h.lsc x w hw (fun _ => x) (v ∘ σ) tendsto_const_nhds (fun i => hv _) hv' r hr'
  obtain ⟨i,hi,hj⟩ := (hl.and ((ha.comp hs.tendsto_atTop).eventually_lt_const hr)).exists
  exact hi.not_ge ((he (σ i)).le.trans hj.le)

theorem RegularCost.minimum (h : RegularCost K F) (hk : WeakCompact K) (x : X) :
    IsLeast (F x '' K) (sInf (F x '' K)) :=
  ⟨h.attained hk x,fun _ hmem => csInf_le (h.lower x) hmem⟩

theorem RegularCost.continuous (h : RegularCost K F) (hk : WeakCompact K) :
    Continuous (fun x => sInf (F x '' K)) := by
  apply continuous_iff_seqContinuous.mpr
  intro z x hx
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_contra hn
    obtain ⟨σ,hs,hσ⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    choose v hv he using fun n => h.attained hk (z (σ n))
    obtain ⟨w,hw,τ,ht,hv'⟩ := hk.2 v hv
    have hr' := hr.trans_le (csInf_le (h.lower x) ⟨w,hw,rfl⟩)
    obtain ⟨n,h'⟩ := (h.lsc x w hw _ _ (hx.comp (hs.comp ht).tendsto_atTop)
      (fun i => hv (τ i)) hv' r hr').exists
    exact hσ (τ n) (h'.trans_eq (he (τ n)))
  intro r hr
  obtain ⟨w,hw,he⟩ := h.attained hk x
  filter_upwards [h.usc x w hw z hx r (he.trans_lt hr)] with n hn
  exact (csInf_le (h.lower (z n)) ⟨w,hw,rfl⟩).trans_lt hn

theorem regularCost_uniform (h : ∀ ε : ℝ, 0 < ε → ∃ G : X → E → ℝ, RegularCost K G ∧
    ∀ x w, w ∈ K → |F x w - G x w| ≤ ε) : RegularCost K F := by
  constructor
  · intro x
    obtain ⟨G,hG,he⟩ := h 1 one_pos
    obtain ⟨b,hb⟩ := hG.lower x
    refine ⟨b-1,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have ht : b ≤ G x w := hb ⟨w,hw,rfl⟩
    linarith only [ht,(abs_le.mp (he x w hw)).1]
  · intro x w hw z v hz hv hu r hr
    obtain ⟨G,hG,he⟩ := h ((F x w-r)/3) (by linarith)
    have ht : r + (F x w-r)/3 < G x w := by linarith only [hr,(abs_le.mp (he x w hw)).2]
    filter_upwards [hG.lsc x w hw z v hz hv hu _ ht] with n hn
    linarith only [hn,(abs_le.mp (he (z n) _ (hv n))).1]
  intro x w hw z hz r hr
  obtain ⟨G,hG,he⟩ := h ((r-F x w)/3) (by linarith)
  have ht : G x w < r - (r-F x w)/3 := by linarith only [hr,(abs_le.mp (he x w hw)).1]
  filter_upwards [hG.usc x w hw z hz _ ht] with n hn
  linarith only [hn,(abs_le.mp (he (z n) w hw)).2]

end HeatRigidity
