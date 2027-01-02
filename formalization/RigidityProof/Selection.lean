module

public import RigidityProof.DecayLabel

/-!
## Exponential selection on matches, including the terminal-only estimate
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {S T t K μ : ℝ} {b x : H g} {u : Input g} {y p : Path g}
  {w : Representative g} {k : ℕ} {φ : H g → ℝ} {R : ℝ}

theorem full_error (hp : Model P) (ha : Adjoint P T y p) (hw : Represents T u p w)
    (hb : b ∈ wells P) (hK : 0 ≤ K)
    (he : ∀ t ∈ Icc 0 T, traceError P y p w t b ≤
      ENNReal.ofReal (K*Real.exp (-μ*min t (T-t)))) : AtWell P T u y b K μ := by
  refine ⟨p,w,ha,hw,_,_,steadyTriple hp hb,fun t ht => (he t ht).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [layers,sub_zero]
  apply mul_le_mul_of_nonneg_left _ hK
  rcases le_total t (T-t) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [min_eq_right h]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem succeeds.selection (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R) :
    ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ ∀ x ∈ initialBall g R,
      matched P k φ R x → selected P x K μ := by
  obtain ⟨S,hS,h⟩ := hp.optimal_system hR
  obtain ⟨A,ν,_,hν,hd⟩ := hs.match_depth hp hR
  obtain ⟨j,hj,hj'⟩ := choose_scale hp A hν
  obtain ⟨K,μ,hK,hμ,he⟩ := margin_error hp hS (reach_pos hp hj) (speed_pos hp hj)
  refine ⟨K,μ,hK,hμ,?_⟩
  intro x hx hm T _ u y ho
  obtain ⟨p,H⟩ := h hx ho
  obtain ⟨w,hw⟩ := H.represent
  obtain ⟨b,hb,hb'⟩ := central_label hp hj ho.1 (fun t ht =>
    (hd hx hm ho t ht).trans (hj' t ht.1))
  exact ⟨b,hb,full_error hp H.adj hw hb hK.le (he H hw hb (Margin.both _ _ _) hb')⟩

theorem succeeds.fast_of_match (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (h : matched P k φ R x) : fast P x (correction P k φ R x) := by
  obtain ⟨K,μ,hK,hμ,he⟩ := hs.selection hp (initial_nonneg hp.geometry hx)
  exact ⟨⟨K,μ,hK,hμ,he x hx h⟩,hs.match_cost hp hx h⟩

theorem succeeds.terminal (hs : succeeds P k φ) (hp : Model P) :
    terminalOnly P (exitLabels P k φ) := by
  obtain ⟨S,hS,h⟩ := hp.optimal_system (zero_le_one.trans (cap_one hp))
  obtain ⟨A,ν,_,hν,hd⟩ := hs.exit_depth hp
  obtain ⟨j,hj,hj'⟩ := choose_scale hp A hν
  obtain ⟨K,μ,hK,hμ,he⟩ := margin_error hp hS (reach_pos hp hj) (speed_pos hp hj)
  refine ⟨K,μ,hK,hμ,?_⟩
  intro b hb T _ u y ho
  obtain ⟨p,H⟩ := h (inCap_bound (well_in_cap hp hb.1)) ho
  obtain ⟨w,hw⟩ := H.represent
  have hi := terminal_label hp hj hb.1 ho.1 (fun t ht => (hd hb ho t ht).trans (hj' t ht.1))
  exact ⟨p,w,_,_,H.adj,hw,steadyTriple hp hb.1,he H hw hb.1 (Margin.terminal _ _) hi⟩

theorem succeeds.one_of_all (hs : succeeds P k φ) (hp : Model P)
    (he : exitLabels P k φ = wells P) : OneWell P := by
  intro R hR
  obtain ⟨K,μ,hK,hμ,h⟩ := hs.selection hp hR
  refine ⟨K,μ,hK,hμ,?_⟩
  intro T hT x hx
  obtain ⟨b,hb⟩ := hs.entrance_nonempty hp hR hx
  exact h x hx ⟨b,hb,he.symm ▸ hb.1⟩ T hT

theorem one_of_exit (hp : Model P) (hk : 8 ≤ k)
    (hc : comparison P k (exitPrice P k)) : OneWell P :=
  (exit_succeeds hp hk hc).one_of_all hp (by ext; simp [exitLabels])

end HeatRigidity
