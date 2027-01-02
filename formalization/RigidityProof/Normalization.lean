module

public import RigidityProof.PrefixLink
public import RigidityProof.EntryCalibration
public import RigidityProof.Periodic

/-!
## The comparison at the true value and one inequality for every successful price
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {R r T : ℝ} {x b c : H g} {u : Input g} {y : Path g}
  {W φ : H g → ℝ}

theorem comparison.add_const (hc : comparison P k φ) (z : ℝ) :
    comparison P k (fun x => φ x + z) := by
  intro b a p c d q hb hd x hx t ht u y hy hu
  have he := hc _ _ _ _ _ _ hb hd _ hx _ ht _ _ hy hu
  unfold charge at he ⊢
  linarith only [he]

theorem value_succeeds (hp : Model P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) : succeeds P k W := by
  have hm := comparison_mean hp hk hc
  have hcont := (hw.continuous hp).continuousOn (s := wells P)
  refine ⟨hk,hcont,hc,fun b hb => ?_⟩
  obtain ⟨c,h₁,h₂,h₃⟩ := below_contact hp hm hw hk hc (fun _ _ => le_rfl) hcont hb rfl
  have hl {a} (ha : a ∈ wells P) := value_le_exit hp hm hw hk ha
  refine ⟨⟨c,h₁,sub_eq_zero.mpr (le_antisymm h₃ (hl h₂))⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact sub_nonneg.mpr (hl (connectedComponentIn_subset _ _ hx))

theorem succeeds.below_value (hs : succeeds P k φ) (hp : Model P)
    (hw : ValueLimit P W) (hx : x ∈ wells P) : φ x ≤ W x := by
  have hm := comparison_mean hp hs.1 hs.2.2.1
  obtain ⟨b,hb,he⟩ := hp.wells_compact.exists_isMinOn hp.wells_nonempty
    ((hw.continuous hp).continuousOn.sub hs.2.1)
  let z := W b - φ b
  have hi (a) (ha : a ∈ wells P) : φ a + z ≤ W a := by
    have hh : z ≤ W a-φ a := he ha
    linarith only [hh]
  obtain ⟨c,_,hc,hh⟩ := below_contact hp hm hw hs.1 (hs.2.2.1.add_const z) hi
    (hs.2.1.add continuousOn_const) hb (by unfold z; ring)
  have hn : exitPrice P k c ≤ φ c + z := hh
  linarith only [hn,hs.below hc,hi x hx]

theorem succeeds.value_contact (hs : succeeds P k φ) (hp : Model P) (hw : ValueLimit P W)
    (hc : c ∈ exitLabels P k φ) : W c = φ c := by
  have hm := comparison_mean hp hs.1 hs.2.2.1
  exact le_antisymm ((value_le_exit hp hm hw hs.1 hc.1).trans_eq hc.2)
    (hs.below_value hp hw hc.1)

theorem succeeds.value_on_component (hs : succeeds P k φ) (hp : Model P)
    (hw : ValueLimit P W) (hb : b ∈ wells P) :
    ∃ c ∈ connectedComponentIn (wells P) b, c ∈ wells P ∧ W c = φ c := by
  obtain ⟨c,hc,hz⟩ := hs.contact hb
  exact ⟨c,hc,hz.1,hs.value_contact hp hw hz⟩

theorem succeeds.quadratic_difference (hs : succeeds P k φ) (hp : Model P)
    (hw : ValueLimit P W) (hb : b ∈ wells P) (hc : c ∈ wells P) :
    (W b - φ b) - (W c - φ c) ≤ (L P + k + d₀ P) * ‖b-c‖^2 := by
  have hm := comparison_mean hp hs.1 hs.2.2.1
  have h₁ := upper_jet hp hm hw hc (well_in_cap hp hb)
  have h₂ := charge_jet hp hs.2.2.1 hc hb
  have h₃ := (real_inner_le_norm (steadyPrice P c-steadyPrice P b) (b-c)).trans
    (mul_le_mul_of_nonneg_right (price_slope hp hc hb) (norm_nonneg _))
  rw [inner_sub_left,norm_sub_rev c b] at h₃
  unfold charge at h₁ h₂
  rw [← neg_sub b c,inner_neg_right,norm_neg] at h₂
  linarith only [h₁,h₂,h₃]

end HeatRigidity
