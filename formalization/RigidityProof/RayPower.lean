module

public import RigidityProof.FutureState

/-!
## Section 5. A single limiting label and polynomial bounds on every bounded calibrated half line
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton

variable {W : H g → ℝ} {T R S C s t : ℝ} {x b : H g} {hp : Model P}
  {U : ℕ → Input g} {Y Z : ℕ → Path g} {D : ℕ → ℝ} {A : ℕ → H g}
  {X : ℝ → E g}

theorem Ray.state_norm (h : Ray hp W S x X) {y : Path g}
    (he : EqOn y (firstPart X) (Icc 0 T)) : StateBound y T (S*‖ones g‖) :=
  fun t ht => by rw [he ht]; exact (h.bounded _ ht.1).1.norm_le

theorem Ray.start (h : Ray hp W S x X) : BoundedBy x S := by
  rw [← h.initial]
  exact (h.bounded _ le_rfl).1

theorem Ray.state_power (hp : Model P) (hw : ValueLimit P W) (h : prefixPower P W)
    (hS : 0 ≤ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ {x : H g} {X : ℝ → E g}, Ray hp W S x X →
      ∃ b ∈ wells P, ∀ t : ℝ, 0 ≤ t → ‖(X t).1-b‖ ≤ A/(1+t)^tailPower P := by
  obtain ⟨A,hA,ha⟩ := calibrated_power hp hw h (mul_nonneg hS (norm_nonneg (ones g)))
  refine ⟨A,hA,?_⟩
  intro x X hx
  have h (i : ℕ) : ∃ b ∈ wells P,
      ∀ t ∈ Icc 0 (i:ℝ), ‖(X t).1-b‖ ≤ A/(1+t)^tailPower P := by
    obtain ⟨u,y,hy,he⟩ := hx.prefix_cal i (by positivity)
    obtain ⟨b,hb,hc⟩ := ha hS hx.start (hx.state_norm he) hy
    exact ⟨b,hb,fun t ht => by have hh := hc _ ht; rw [he ht] at hh; exact hh⟩
  choose B hB hv using h
  obtain ⟨b,hb,σ,hσ,hl⟩ := hp.wells_compact.tendsto_subseq hB
  refine ⟨b,hb,fun t ht => le_of_tendsto (hl.const_sub (X t).1).norm ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually
    (eventually_ge_atTop t)] with i hi
  exact hv _ _ ⟨ht,hi⟩

def rayPower (hp : Model P) (W : H g → ℝ) : Prop :=
  ∀ S : ℝ, 0 ≤ S → ∃ A : ℝ, 0 < A ∧ ∀ {x : H g} {X : ℝ → E g}, Ray hp W S x X →
    ∃ b ∈ wells P, ∀ t : ℝ, 0 ≤ t → ‖X t-label P b‖ ≤ A/(1+t)^tailPower P

theorem ray_power (hp : Model P) (hw : ValueLimit P W) (h : prefixPower P W) : rayPower hp W := by
  intro S hS
  obtain ⟨A,hA,ha⟩ := Ray.state_power hp hw h hS
  obtain ⟨L,hL,hl⟩ := future_lip hp (size P S)
  refine ⟨L*A,mul_pos (zero_lt_one.trans_le hL) hA,?_⟩
  intro x X hx
  obtain ⟨b,hb,hb'⟩ := ha hx
  refine ⟨b,hb,fun t ht => ?_⟩
  rw [mul_div_assoc]
  refine hl (Y := fun _ => label P b) (d := A/(1+t)^tailPower P) ht (by positivity) hx.arc (show Arc 0 (Ici 0) (fun _ => label P b) (fun _ => field hp (label P b)) from Arc.stationary (steady hp hb)) (fun r hr => ?_)
  have hr' := ht.trans hr
  exact ⟨box_mono (hx.bounded r hr') (le_max_left ..),mem_size hp hb S,
    (hb' _ hr').trans (div_le_div_of_nonneg_left hA.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _))⟩

end Hamilton

end HeatRigidity
