module

public import RigidityProof.Clip

/-!
## Uniform compactness on the closed unit interval and the interior limit
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {R a : ℝ} {x : H g} {T : ℕ → ℝ} {u : ℕ → Input g}
  {y : ℕ → Path g} {φ : H g → ℝ} {Γ : Path g}

theorem optimizing.subseq (ho : optimizing P x T u y) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    optimizing P x (T ∘ σ) (u ∘ σ) (y ∘ σ) :=
  ⟨ho.1.comp hσ.tendsto_atTop,fun j => ho.2 (σ j)⟩

structure CoreLimit (P : Problem g) (k : ℕ) (R a : ℝ) (x : H g)
    (T : ℕ → ℝ) (u : ℕ → Input g) (y : ℕ → Path g) (Γ : Path g) : Prop where
  opt : optimizing P x T u y
  cores : ∀ j, Core P k R a (T j) x (u j) (y j)
  cont : ContinuousOn Γ (Icc 0 1)
  limit : TendstoUniformlyOn (fun j => clipped P k R a (T j) (y j)) Γ atTop (Icc 0 1)

theorem core_extract (hp : Model P) (hk : 8 ≤ k) (ho : optimizing P x T u y)
    (hc : ∀ n, Core P k R a (T n) x (u n) (y n)) :
    ∃ (σ : ℕ → ℕ) (Γ : Path g), StrictMono σ ∧
      CoreLimit P k R a x (T ∘ σ) (u ∘ σ) (y ∘ σ) Γ := by
  let f := fun j => clipped P k R a (T j) (y j)
  have he : Tendsto (fun n => coreError P k a (T n)) atTop (𝓝 0) :=
    (coreError_tendsto hp hk a).comp ho.1
  have hi := he.const_mul (1+Cs P)
  rw [mul_zero] at hi
  have hf (ε : ℝ) (hε : 0 < ε) : ∃ N, equiAfter f ε N :=
    modulus_equi hi (ho.1.const_div_atTop 1) (modulus := coreModulus P a)
      (by unfold coreModulus; fun_prop) (by simp [coreModulus])
      (coreModulus_mono hp (hc 0).scale) (fun n => (hc n).clip_osc hp hk) ε hε
  obtain ⟨Γ,hΓ,σ,hσ,ht⟩ := near_ascoli hp.wells_compact he
    (fun n => (hc n).clip_cont.continuousOn)
    (fun n t _ => (hc n).at_state hp hk ((hc n).clip_mem t)) hf
  exact ⟨σ,Γ,hσ,ho.subseq hσ,fun _ => hc _,hΓ,ht⟩

theorem succeeds.extract (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (ho : optimizing P x T u y) :
    ∃ (σ : ℕ → ℕ) (Γ : Path g) (a : ℝ), StrictMono σ ∧
      CoreLimit P k R a x (T ∘ σ) (u ∘ σ) (y ∘ σ) Γ := by
  obtain ⟨a,_,ha⟩ := hs.cores hp hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ho.1.eventually ha)
  let τ := fun n : ℕ => N+n
  have ht : StrictMono τ := fun _ _ h => Nat.add_lt_add_left h _
  obtain ⟨σ,Γ,hσ,h⟩ := core_extract hp hs.1 (ho.subseq ht)
    (fun n => hN (τ n) (Nat.le_add_right _ _) _ _ (ho.2 _).2)
  exact ⟨τ ∘ σ,Γ,a,ht.comp hσ,h⟩

theorem CoreLimit.state (l : CoreLimit P k R a x T u y Γ) : stateLimit T y Γ := by
  intro s t hst h
  have hl := h (left_mem_Icc.mpr hst)
  have hr := h (right_mem_Icc.mpr hst)
  apply (l.limit.mono (h.trans Ioo_subset_Icc_self)).congr
  filter_upwards [l.opt.1.eventually (clipped_eq P k R a hl.1 hr.2)] with j hj using hj _

theorem state_unique {Λ : Path g} (hc : ContinuousOn Γ (Icc 0 1))
    (hc' : ContinuousOn Λ (Icc 0 1)) (h : stateLimit T y Γ) (h' : stateLimit T y Λ) :
    EqOn Γ Λ (Icc 0 1) := by
  have he : EqOn Γ Λ (Ioo 0 1) := fun t ht =>
    tendsto_nhds_unique (Switch.Spectral.OnIntervals.pointwise h ht)
      (Switch.Spectral.OnIntervals.pointwise h' ht)
  exact he.of_subset_closure hc hc' Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])

end HeatRigidity
