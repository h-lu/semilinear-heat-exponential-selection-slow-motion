module

public import RigidityProof.ClipLimit

/-!
## Identification of both limiting labels, including ties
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

theorem trace_to_well {z b : ℕ → H g} {c : H g} {e : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 c)) (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ n, dist (z n) (b n) ≤ e n) : Tendsto b atTop (𝓝 c) :=
  hz.congr_dist (squeeze_zero (fun _ => dist_nonneg) hd he)

theorem vanishing_test {b : ℕ → H g} {c : H g} {F : H g → ℝ} {e : ℕ → ℝ}
    (hp : Model P) (hF : ContinuousOn F (wells P)) (hn : ∀ b ∈ wells P, 0 ≤ F b)
    (hb : ∀ n, b n ∈ wells P) (ht : Tendsto b atTop (𝓝 c))
    (he : Tendsto e atTop (𝓝 0)) (hd : ∀ n, F (b n) ≤ e n) :
    c ∈ wells P ∧ F c = 0 := by
  have hc := hp.wells_compact.isClosed.mem_of_tendsto ht (Eventually.of_forall hb)
  have hi := (hF c hc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hb⟩)
  exact ⟨hc,(le_of_tendsto_of_tendsto' hi he hd).antisymm (hn c hc)⟩

theorem CoreLimit.well (l : CoreLimit P k R a x T u y Γ) (hp : Model P) (hk : 8 ≤ k)
    {t : ℝ} (ht : t ∈ Icc 0 1) : Γ t ∈ wells P := by
  choose b hb he using fun n => (l.cores n).at_state hp hk ((l.cores n).clip_mem t)
  exact hp.wells_compact.isClosed.mem_of_tendsto
    (trace_to_well (l.limit.tendsto_at ht) ((coreError_tendsto hp hk a).comp l.opt.1)
      (b := b) (fun n => by rw [dist_eq_norm]; exact he n)) (Eventually.of_forall hb)

theorem CoreLimit.labels (l : CoreLimit P k R a x T u y Γ) (hp : Model P) (hs : succeeds P k φ)
    (hx : x ∈ initialBall g R) :
    Γ 0 ∈ entranceLabels P k φ R x ∧ Γ 1 ∈ exitLabels P k φ := by
  choose b hb c hc h₁ h₂ h₃ h₄ using fun n => (l.cores n).labels hp hs hx
  have ht := (coreError_tendsto hp hs.1 a).comp l.opt.1
  have he := (hs.loss_zero hp hx a).comp l.opt.1
  have hi := trace_to_well (l.limit.tendsto_at (left_mem_Icc.mpr zero_le_one)) ht (b := b)
    (fun n => by rw [(l.cores n).clip_zero]; exact h₃ n)
  have hj := trace_to_well (l.limit.tendsto_at (right_mem_Icc.mpr zero_le_one)) ht (b := c)
    (fun n => by rw [(l.cores n).clip_one]; exact h₄ n)
  obtain ⟨hl,hL⟩ := vanishing_test hp (hs.left_cont hp hx)
    (fun _ => hs.left_nonneg hp hx) hb hi he h₁
  obtain ⟨hr,hR⟩ := vanishing_test hp (hs.right_cont hp) (fun _ => hs.right_nonneg) hc hj he h₂
  exact ⟨⟨hl,sub_eq_zero.mp hL⟩,⟨hr,sub_eq_zero.mp hR⟩⟩

theorem succeeds.endpoints (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R) :
    endpointLabels P x (entranceLabels P k φ R x) (exitLabels P k φ) := by
  intro T u y ho Γ hc he
  obtain ⟨σ,Λ,_,hσ,l⟩ := hs.extract hp hx ho
  have hh : stateLimit (T ∘ σ) (y ∘ σ) Γ := Switch.Spectral.OnIntervals.subseq he hσ
  have h := state_unique hc l.cont hh l.state
  rw [h (left_mem_Icc.mpr zero_le_one),h (right_mem_Icc.mpr zero_le_one)]
  exact l.labels hp hs hx

theorem interior_ne {Λ : Path g} (hc : ContinuousOn Λ (Icc 0 1)) (he : Λ 0 ≠ Λ 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, Λ s ≠ Λ t := by
  by_contra! h
  have hh : EqOn Λ (fun _ => Λ (1/2)) (Icc 0 1) :=
    (show EqOn Λ (fun _ => Λ (1/2)) (Ioo 0 1) from
      fun s hs => h s hs _ ⟨by norm_num,by norm_num⟩).of_subset_closure hc continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  exact he ((hh (left_mem_Icc.mpr zero_le_one)).trans (hh (right_mem_Icc.mpr zero_le_one)).symm)

theorem CoreLimit.moving (l : CoreLimit P k R a x T u y Γ) (hp : Model P) (hs : succeeds P k φ)
    (hx : x ∈ initialBall g R) (hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    movingPath P Γ := by
  obtain ⟨hl,hr⟩ := l.labels hp hs hx
  have he : Γ 0 ≠ Γ 1 := fun h => Set.disjoint_left.mp hd (h ▸ hl) hr
  have h := isPreconnected_Icc.image Γ l.cont
  have hi := h.subset_connectedComponentIn (F := wells P)
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))
    (by rintro _ ⟨t,ht,rfl⟩; exact l.well hp hs.1 ht)
  exact ⟨l.cont,hl.1,fun _ ht => hi (mem_image_of_mem _ ht),he,interior_ne l.cont he⟩

end HeatRigidity
