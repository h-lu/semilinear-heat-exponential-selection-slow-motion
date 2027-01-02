module

public import RigidityProof.TripleConvergence

/-!
## Theorem 2.4. Matching and rigidity for every successful test
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

theorem theorem_2_4 (P : Problem g) (_hP : Model P)
    (k : ℕ) (φ : H g → ℝ) (_hs : succeeds P k φ) :
    let Z := exitLabels P k φ
    (∀ R : ℝ, 0 ≤ R →
      (∀ x ∈ initialBall g R,
        let A := correction P k φ R x
        let E := entranceLabels P k φ R x
        IsLeast (score P k φ R x '' wells P) A ∧ dichotomy P x A ∧
        ((E ∩ Z).Nonempty → fast P x A ∧ midpointLimits P x (E ∩ Z)) ∧
        (Disjoint E Z → slow P x A ∧ endpointLabels P x E Z)) ∧
      ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ ∀ x ∈ initialBall g R,
        (entranceLabels P k φ R x ∩ Z).Nonempty → selected P x K μ) ∧
    (∀ b ∈ wells P, ∀ R : ℝ, BoundedBy b R → entranceLabels P k φ R b = {b}) ∧
    terminalOnly P Z ∧ (OneWell P ↔ Z = wells P) := by
  refine ⟨fun R hR => ⟨?_,_hs.selection _hP hR⟩,
    (fun _ hb _ hr => _hs.single _hP hb hr),_hs.terminal _hP,_hs.one_iff _hP⟩
  intro x hx
  exact ⟨_hs.correct_least _hP hR hx,_hs.alternatives _hP hx,
    fun h => ⟨_hs.fast_of_match _hP hx h,_hs.midpoints _hP hx h⟩,
    fun h => ⟨_hs.slow_of_disjoint _hP hx h,_hs.endpoints _hP hx⟩⟩

end HeatRigidity
