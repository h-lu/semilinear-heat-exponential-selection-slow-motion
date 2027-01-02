module

public import RigidityProof.Visits

/-!
## Corollary 10.5 and the relatively open slow region
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

theorem corollary_10_5 (P : Problem g) (_hP : Model P)
    (k : ℕ) (φ : H g → ℝ) (_hs : succeeds P k φ)
    (R : ℝ) (_hR : 0 ≤ R) (x : H g) (_hx : x ∈ initialBall g R)
    (_hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    ∀ j : ℕ, 2 ≤ j → ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      0 < T ∧ ∀ u y, Optimal P T x u y → visits P T u y j η ε := by
  exact fun j _ => _hs.visits _hP _hx _hd j

theorem succeeds.open_slow {k : ℕ} {φ : H g → ℝ} (hs : succeeds P k φ)
    (hp : Model P) (h : ¬OneWell P) :
    ∃ (R : ℝ) (O : Set (H g)) (b : H g),
      0 < R ∧ IsOpen O ∧ b ∈ wells P ∧ b ∈ initialBall g R ∩ O ∧
      ∀ x ∈ initialBall g R ∩ O, ∃ A, slow P x A := by
  have hn : ¬wells P ⊆ exitLabels P k φ :=
    fun he => h ((hs.one_iff hp).2 (Set.Subset.antisymm (fun _ ha => ha.1) he))
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp hn
  have hr := zero_lt_one.trans_le (Bounds.cap_one hp)
  have hx : b ∈ initialBall g (Bounds.cap P) := inCap_bound (well_in_cap hp hb)
  obtain ⟨O,hO,he⟩ := hs.open_mismatch hp hr.le
  refine ⟨Bounds.cap P,O,b,hr,hO,hb,⟨hx,(he b hx).mpr ?_⟩,
    fun x h => ⟨_,hs.slow_of_disjoint hp h.1 ((he x h.1).mp h.2)⟩⟩
  rw [hs.single hp hb hx]
  exact Set.disjoint_singleton_left.mpr hb'

theorem succeeds.geometry_and_paths {k : ℕ} {φ : H g → ℝ} (hs : succeeds P k φ)
    (hp : Model P) :
    steadyGeometry P ∧
    (∀ x : H g, (∃ R : ℝ, 0 < R ∧ x ∈ initialBall g R) → ∃ A, dichotomy P x A) ∧
    (¬OneWell P → ∃ (R : ℝ) (O : Set (H g)) (b : H g),
      0 < R ∧ IsOpen O ∧ b ∈ wells P ∧ b ∈ initialBall g R ∩ O ∧
      ∀ x ∈ initialBall g R ∩ O, ∃ A, slow P x A) :=
  ⟨steady_geometry hp hs.1 hs.2.2.1,
    fun _ ⟨_,_,hx⟩ => ⟨_,hs.alternatives hp hx⟩,hs.open_slow hp⟩

end HeatRigidity
