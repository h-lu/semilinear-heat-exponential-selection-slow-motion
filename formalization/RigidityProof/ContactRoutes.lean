module

public import RigidityProof.Routes
public import RigidityProof.Correction

/-!
## From contact on each component to equality and uniformly bounded travel
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {E : Type} [NormedAddCommGroup E] {M Z : Set E} {x y : E} {K L : ℝ}

theorem travel_component
    (hl : ∀ x ∈ M, ∃ L, ∀ᶠ y in 𝓝[M] x, Travels M x y L)
    (hx : x ∈ M) (hy : y ∈ connectedComponentIn M x) : ∃ K, Travels M x y K := by
  have h (a) (ha : a ∈ connectedComponentIn M x) :
      ∀ᶠ b in 𝓝[connectedComponentIn M x] a, ∃ K, Travels M a b K := by
    obtain ⟨K,hK⟩ := hl a (connectedComponentIn_subset _ _ ha)
    exact (hK.filter_mono (nhdsWithin_mono _ (connectedComponentIn_subset _ _))).mono
      fun _ h => ⟨K,h⟩
  exact isPreconnected_connectedComponentIn.induction₂ (fun a b => ∃ K, Travels M a b K) h
    (fun _ _ _ _ _ _ ⟨_,hh⟩ ⟨_,hh'⟩ => ⟨_,hh.trans hh'⟩)
    (fun _ _ _ _ ⟨_,hh⟩ => ⟨_,hh.symm⟩) (mem_connectedComponentIn hx) hy

theorem travel_uniform (hm : IsCompact M)
    (hl : ∀ x ∈ M, ∃ L, ∀ᶠ y in 𝓝[M] x, Travels M x y L)
    (hz : ∀ x ∈ M, ∃ z ∈ connectedComponentIn M x, z ∈ Z) :
    ∃ K, 0 < K ∧ ∀ x ∈ M, ∃ z ∈ Z, Travels M x z K := by
  apply hm.induction_on (p := fun S => ∃ K, 0 < K ∧ ∀ x ∈ S, ∃ z ∈ Z, Travels M x z K)
  · exact ⟨1,one_pos,by simp⟩
  · exact fun _ _ h ⟨K,hK,h'⟩ => ⟨K,hK,fun x hx => h' x (h hx)⟩
  · rintro s t ⟨K,hK,h⟩ ⟨L,_,h'⟩
    refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
    rintro x (hx|hx)
    · obtain ⟨z,hz',hi⟩ := h x hx
      exact ⟨z,hz',hi.mono (le_max_left _ _)⟩
    obtain ⟨z,hz',hi⟩ := h' x hx
    exact ⟨z,hz',hi.mono (le_max_right _ _)⟩
  intro x hx
  obtain ⟨z,hz',hz''⟩ := hz x hx
  obtain ⟨K,hK⟩ := travel_component hl hx hz'
  obtain ⟨L,hL⟩ := hl x hx
  exact ⟨_,hL,max 1 (2*(L+K)),one_pos.trans_le (le_max_left _ _),fun y hy =>
    ⟨z,hz'',((Travels.symm hy).trans hK).mono (le_max_right _ _)⟩⟩

theorem Travels.flat (h : Travels M x y K) {F : E → ℝ} (hl : 0 ≤ L)
    (hf : ∀ a ∈ M, ∀ b ∈ M, F a-F b ≤ L * ‖a-b‖^2) : F x ≤ F y := by
  apply sub_nonpos.mp
  apply ge_of_tendsto ((tendsto_const_nhds (x := L*K^2)).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨b,hb,h₀,h₁,hi⟩ := h.steps hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh (i : ℕ) : F x-F (b i) ≤ i*(L*(K/n)^2) := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      have he := (hf _ (hb i) _ (hb (i+1))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hi i) 2) hl)
      push_cast
      linarith only [ih,he]
  rw [← h₁]
  exact (hh n).trans_eq (by field_simp)

open Bounds
variable {k : ℕ} {W φ : H g → ℝ}

theorem succeeds.routes (hs : succeeds P k φ) (hp : Model P) :
    ∃ K, 0 < K ∧ ∀ x ∈ wells P, ∃ z ∈ exitLabels P k φ, Travels (wells P) x z K :=
  travel_uniform hp.wells_compact (fun _ hx =>
    (Elliptic.well_chart hp hs.1 hs.2.2.1 hx).some.routes) (fun _ => hs.contact)

theorem succeeds.eq_value (hs : succeeds P k φ) (hp : Model P) (hw : ValueLimit P W) :
    EqOn φ W (wells P) := by
  intro b hb
  obtain ⟨_,_,h⟩ := hs.routes hp
  obtain ⟨c,hc,he⟩ := h b hb
  have hi := he.flat (F := fun x => W x-φ x)
    (show 0 ≤ L P + k + d₀ P by have := L_pos hp; have := d₀_pos hp; positivity)
    (fun _ h₁ _ h₂ => hs.quadratic_difference hp hw h₁ h₂)
  exact le_antisymm (hs.below_value hp hw hb) (by linarith only [hi,hs.value_contact hp hw hc])

end HeatRigidity
