module

public import RigidityProof.VisitWindow

/-!
## Uniform lower bound on visit separation and passage to all optimizers
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {R a ε δ : ℝ} {j k : ℕ} {x : H g} {T : ℕ → ℝ}
  {u : ℕ → Input g} {y : ℕ → Path g} {Γ : Path g} {φ : H g → ℝ}

theorem CoreLimit.visits (l : CoreLimit P k R a x T u y Γ) (hp : Model P)
    (hx : x ∈ initialBall g R) (hk : 8 ≤ k) (hδ : 0 < δ)
    (hd : δ ≤ dist (Γ 0) (Γ 1)) (j : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, HeatRigidity.visits P (T n) (u n) (y n) j (δ/(j+1)) ε := by
  obtain ⟨S,hS,hs⟩ := hp.optimal_system (initial_nonneg hp.geometry hx)
  choose p H using fun n => hs hx (l.opt.2 n).2
  choose w hw using fun n => (H n).represent
  obtain ⟨C,hC,he⟩ := trace_window hp hS
  obtain ⟨τ,hτ,hm,hb⟩ := visit_times l.cont hδ hd j
  have hi (i : Fin j) := l.well hp hk (Ioo_subset_Icc_self (hτ i))
  have hv := fun i => l.state.visit l.cont l.opt.1 (hτ i) (hi i) H hw hC he hε
  have ht : ∀ᶠ n in atTop, ∀ i m, i < m → T n*τ i+Real.sqrt (T n) < T n*τ m := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro m
    by_cases h : i < m
    · exact (sqrt_short l.opt.1 (hm h)).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [eventually_all.mpr hv,ht] with n hn ht'
  exact ⟨p n,w n,fun i => T n*τ i,Γ ∘ τ,steadyInput P ∘ Γ ∘ τ,steadyPrice P ∘ Γ ∘ τ,
    (H n).adj,hw n,ht',hb,fun i => ⟨(hn i).1,(hn i).2.1,steadyTriple hp (hi i),(hn i).2.2⟩⟩

theorem optimizing_eventually (P : Problem g) (x : H g)
    (Q : ℝ → Input g → Path g → Prop)
    (h : ∀ T u y, optimizing P x T u y → ∃ n, Q (T n) (u n) (y n)) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧ ∀ u y, Optimal P T x u y → Q T u y := by
  by_contra he
  have hf : ∃ᶠ T : ℝ in atTop, ¬(0 < T ∧ ∀ u y, Optimal P T x u y → Q T u y) :=
    not_eventually.mp he
  have hg (n : ℕ) : ∃ T : ℝ, (n:ℝ) < T ∧ ∃ u y, Optimal P T x u y ∧ ¬Q T u y := by
    obtain ⟨T,hT,ht⟩ := frequently_atTop'.mp hf n
    have h' : ¬∀ u y, Optimal P T x u y → Q T u y := fun h => ht ⟨lt_of_le_of_lt (Nat.cast_nonneg _) hT,h⟩
    push Not at h'
    exact ⟨T,hT,h'⟩
  choose T hT u y ho hh using hg
  have hi : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (hT n).le) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := h T u y ⟨hi,fun n => ⟨lt_of_le_of_lt (Nat.cast_nonneg _) (hT n),ho n⟩⟩
  exact hh n hn

theorem succeeds.visits (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) (j : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      0 < T ∧ ∀ u y, Optimal P T x u y → HeatRigidity.visits P T u y j η ε := by
  obtain ⟨δ,hδ,h⟩ := hs.separation hp hx hd
  refine ⟨δ/(j+1),by positivity,fun ε hε => optimizing_eventually P x
    (fun T u y => HeatRigidity.visits P T u y j (δ/(j+1)) ε) ?_⟩
  intro T u y ho
  obtain ⟨σ,Γ,a,_,l⟩ := hs.extract hp hx ho
  obtain ⟨hl,hr⟩ := l.labels hp hs hx
  have hi := h _ hl.1 _ hr.1
  rw [leftGap,hl.2,sub_self,rightGap,hr.2,sub_self,zero_add,zero_add] at hi
  obtain ⟨n,hn⟩ := (l.visits hp hx hs.1 hδ hi j hε).exists
  exact ⟨σ n,hn⟩

end HeatRigidity
