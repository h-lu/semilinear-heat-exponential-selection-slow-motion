module

public import RigidityProof.TwoSided

/-!
## Section 5. Calibration on each fixed prefix of the chosen optimizers
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {W : H g → ℝ} {T R K : ℝ} {x : H g}
  {U : ℕ → Input g} {Y : ℕ → Path g} {D : ℕ → ℝ} {X : ℕ → H g}

theorem optimal_window (hp : Model P) (hw : ValueLimit P W)
    (hT : 0 ≤ T) (hx : Tendsto X atTop (𝓝 x)) (hD : Tendsto D atTop atTop)
    (he : ∀ᶠ i in atTop, ‖X i‖ ≤ R ∧ T ≤ D i ∧ Optimal P (D i) (X i) (U i) (Y i)) :
    ∃ u y, Calibrated P W T x u y ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) y atTop (Icc 0 T) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let τ (i : ℕ) := i+m
  have hτ : StrictMono τ := strictMono_id.add_const _
  have h (i) := hm (τ i) (Nat.le_add_left _ _)
  have hy (i) := (h i).2.2.1.restrict hp.geometry hT (h i).2.1
  obtain ⟨C,_,hc⟩ := hp.bounded_actions R 0
  have hi (i) := hc (h i).1 (h i).2.2.1 (sub_nonpos.mpr (h i).2.2.cost_eq.le) le_rfl hT (h i).2.1
  let d i := HeatSelection.defect P W (U (τ i)) (Y (τ i)) 0 T
  have hd : Tendsto d atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · exact fun _ hr => Eventually.of_forall fun i =>
        hr.trans_le ((hy i).defect_nonneg hp hw le_rfl hT le_rfl)
    intro r hr
    obtain ⟨L,_,hL⟩ := hw.small_defect hp R (half_pos hr)
    filter_upwards [(hD.comp hτ.tendsto_atTop).eventually (eventually_ge_atTop (T+L))] with i hh
    exact (hL (h i).1 (h i).2.2 le_rfl hT hh).trans_lt (half_lt_self hr)
  obtain ⟨u,y,ha,σ,hσ,hl⟩ := hw.calibrated_subseq hp hy (hx.comp hτ.tendsto_atTop) hi hd
    (fun _ => le_rfl)
  exact ⟨u,y,ha,τ ∘ σ,hτ.comp hσ,hl⟩

def prefixPower (P : Problem g) (W : H g → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 < A ∧ ∀ x ∈ initialBall g R, ∀ T : ℝ, 0 ≤ T →
    ∃ u y, Calibrated P W T x u y ∧ ∃ b ∈ wells P,
      ∀ t ∈ Icc 0 T, ‖y t-b‖ ≤ A/(1+t)^tailPower P

theorem samples_prefix (hp : Model P) (hw : ValueLimit P W) (h : richSamples P) :
    prefixPower P W := by
  intro R hR
  obtain ⟨K,hK,hs⟩ := h R hR
  obtain ⟨A,hA,ha⟩ := recover hp hR.le hK
  refine ⟨A,hA,fun x hx T hT => ?_⟩
  obtain ⟨X,D,U,Y,hX,hD,he⟩ := sample_sequence (hs x hx)
  obtain ⟨u,y,hy,σ,hσ,hl⟩ := optimal_window (U := U) (Y := Y) (R := R*‖ones g‖)
    hp hw hT hX hD (by
      filter_upwards [hD.eventually (eventually_ge_atTop T)] with i hi
      exact ⟨BoundedBy.norm_le (he i).1,hi,(he i).2.2.1⟩)
  have hv (i : ℕ) := ha (he i).1 (he i).2.2.1
    (show (i:ℝ)+1 ∈ Icc 0 (D i) by
      exact ⟨by positivity,by linarith [(he i).2.1,Nat.cast_nonneg (α := ℝ) i]⟩)
    (initial_windows hK (he i).2.2.2)
  choose b hb hd using hv
  obtain ⟨c,hc,τ,hτ,ht⟩ := hp.wells_compact.tendsto_subseq (fun i => hb (σ i))
  refine ⟨u,y,hy,c,hc,fun t ht' => ?_⟩
  refine le_of_tendsto (((hl.tendsto_at ht').comp hτ.tendsto_atTop).sub ht).norm ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (hσ.comp hτ).tendsto_atTop).eventually
    (eventually_ge_atTop (2*t))] with i hi
  change 2*t ≤ (σ (τ i):ℝ) at hi
  have hh := hd (σ (τ i)) t ⟨ht'.1,by linarith [ht'.1]⟩
  rw [profile_left (by linarith)] at hh
  exact hh

end HeatRigidity
