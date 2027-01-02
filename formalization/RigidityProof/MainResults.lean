module

public import RigidityProof.Success
public import RigidityProof.TwoSided
public import RigidityProof.Ends
public import RigidityProof.Theorem24

/-!
## Theorems 1.2, 1.3, 2.3 and Corollary 11.1
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

theorem theorem_1_2 (P : Problem g) (_hP : Model P) :
    IsGreatest (counts P) (sSup (counts P)) ∧
    (initialObservation P ↔ depthBound P) ∧ (twoSidedObservation P ↔ OneWell P) := by
  refine ⟨counts_greatest _hP,⟨?_,depth_initial _hP⟩,⟨?_,oneWell_twoSided _hP⟩⟩
  · intro hi
    obtain ⟨k,φ,hs⟩ := initial_succeeds _hP hi
    exact hs.depth _hP
  intro ht
  obtain ⟨k,φ,hs⟩ := initial_succeeds _hP (twoSided_initial ht)
  exact hs.one_of_twoSided _hP ht

theorem theorem_1_3 (P : Problem g) (_hP : Model P) (_hI : initialObservation P) :
    steadyGeometry P ∧
    (∀ x : H g, (∃ R : ℝ, 0 < R ∧ x ∈ initialBall g R) → ∃ A, dichotomy P x A) ∧
    (¬OneWell P → ∃ (R : ℝ) (O : Set (H g)) (b : H g),
      0 < R ∧ IsOpen O ∧ b ∈ wells P ∧ b ∈ initialBall g R ∩ O ∧
      ∀ x ∈ initialBall g R ∩ O, ∃ A, slow P x A) := by
  obtain ⟨k,φ,hs⟩ := initial_succeeds _hP _hI
  exact hs.geometry_and_paths _hP

theorem theorem_2_3 (P : Problem g) (_hP : Model P) :
    scalesDefined P ∧ endsDefined P ∧
    (initialObservation P ↔ ∃ k φ, succeeds P k φ) ∧
    (OneWell P ↔ ∃ k : ℕ, 8 ≤ k ∧ comparison P k (exitPrice P k)) ∧
    (∀ k φ, succeeds P k φ →
      (∀ b ∈ wells P, IsGLB (excessValue P b '' Ioi 0) (φ b)) ∧
      ∀ j ψ, succeeds P j ψ → EqOn φ ψ (wells P)) := by
  refine ⟨scales_defined _hP,ends_defined _hP,⟨initial_succeeds _hP,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨k,φ,hs⟩
    exact hs.initial _hP
  · intro he
    obtain ⟨k,φ,hs⟩ := initial_succeeds _hP (twoSided_initial (oneWell_twoSided _hP he))
    exact ⟨k,hs.1,hs.exit_comparison ((hs.one_iff _hP).mp he)⟩
  · rintro ⟨k,hk,hc⟩
    exact one_of_exit _hP hk hc
  exact fun _ _ hs => ⟨fun _ hb => hs.glb _hP hb, fun _ _ hj => hs.unique _hP hj⟩

theorem corollary_11_1 (P : Problem g) (_hP : Model P)
    (_hf : ¬∃ k φ, succeeds P k φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K →
      ∃ (O : Set (H g)) (l₀ : ℕ) (T₀ : ℝ),
        IsOpen O ∧ (initialBall g R ∩ O).Nonempty ∧ (l₀ : ℝ) + 1 < T₀ ∧
        ∀ x ∈ initialBall g R ∩ O, ∀ T : ℝ, T₀ ≤ T → ∀ u y, Optimal P T x u y →
          ∃ l : ℕ, l ≤ l₀ ∧ K < (1 + (l : ℝ)) ^ power P * window P y l := by
  exact samples_obstruction fun h => _hf (samples_succeed _hP h)

end HeatRigidity
