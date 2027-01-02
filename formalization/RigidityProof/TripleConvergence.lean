module

public import RigidityProof.RescaledWindows

/-!
## One sequence of representatives for the entire open interval
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {k : ℕ} {R a : ℝ} {x : H g} {T : ℕ → ℝ} {u : ℕ → Input g}
  {y : ℕ → Path g} {φ : H g → ℝ} {Γ : Path g}

theorem stateLimit.triple (h : stateLimit T y Γ) (hp : Model P) (hx : x ∈ initialBall g R)
    (ho : optimizing P x T u y) (hc : ContinuousOn Γ (Icc 0 1))
    (hw : ∀ t ∈ Icc (0:ℝ) 1, Γ t ∈ wells P) : tripleLimit P T u y Γ := by
  obtain ⟨S,hS,hs⟩ := hp.optimal_system (initial_nonneg hp.geometry hx)
  choose p H using fun j => hs hx (ho.2 j).2
  choose w hv using fun j => (H j).represent
  refine ⟨p,w,steadyInput P ∘ Γ,steadyPrice P ∘ Γ,fun j => ⟨(H j).adj,hv j⟩,
    fun t ht => steadyTriple hp (hw t ht),?_⟩
  obtain ⟨C,hC,he⟩ := trace_window hp hS
  intro l r hl hlr hr ε hε
  let η := ε/(2*C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d,hd,hd'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((exp_neg_tendsto (backRate_pos hp.geometry)).eventually_le_const hη)).exists
  filter_upwards [h.window hc ho.1 hl hlr hr hd hη] with j hj
  intro τ hτ
  obtain ⟨ht,ht',ht'',hy⟩ := hj τ hτ
  refine (he (H j) (hv j) (hw _ (Icc_subset_Icc hl.le hr.le hτ)) ht (Or.inl ht') hd ht''
    hη.le hy).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd') hC.le).trans_eq
    (by unfold η; field_simp; ring)

theorem succeeds.slow_of_disjoint (hs : succeeds P k φ) (hp : Model P)
    (hx : x ∈ initialBall g R) (hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    slow P x (correction P k φ R x) := by
  refine ⟨hs.slow_cost hp hx hd,?_⟩
  intro T u y ho
  obtain ⟨σ,Γ,_,hσ,l⟩ := hs.extract hp hx ho
  exact ⟨σ,Γ,hσ,l.moving hp hs hx hd,l.state,l.state.triple hp hx l.opt l.cont
    (fun _ ht => l.well hp hs.1 ht)⟩

theorem succeeds.alternatives (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R) :
    dichotomy P x (correction P k φ R x) := by
  refine ⟨hs.limit hp hx,?_,fast_slow_disjoint⟩
  by_cases hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)
  · exact Or.inr (hs.slow_of_disjoint hp hx hd)
  exact Or.inl (hs.fast_of_match hp hx (Set.not_disjoint_iff_nonempty_inter.mp hd))

end HeatRigidity
