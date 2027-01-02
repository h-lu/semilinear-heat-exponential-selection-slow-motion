module

public import RigidityProof.Dissipation
public import RigidityProof.Scales

/-!
## Bounded comparisons on translated intervals and choice of a cut (§8)
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b c p q : H g} {a d : U g} {u : Input g} {y : Path g}
  {s t T l r : ℝ} {k : ℕ} {φ : H g → ℝ}

theorem cap_margin (hp : Model P) (hb : (b,a) ∈ optima P) {G : Gradient g}
    (hz : ZeroTrace b G) :
    1 + gradientLength G + supSize b + ‖a‖ ≤ (scales P).cap := by
  have he := (steadySizes_max hp).2 (show gradientLength G + supSize b + ‖a‖ ∈ steadySizes P
    from ⟨b,a,G,hb,hz,rfl⟩)
  rw [Bounds.scales_eq]
  exact le_trans (by linarith only [he]) (Bounds.cap_ge hp)

theorem well_in_cap (hp : Model P) (hb : b ∈ wells P) : inCap P b := by
  obtain ⟨G,D,hz,_⟩ := well_dirichlet hb
  have he := cap_margin hp (steadyInput_mem hb) hz
  exact ⟨G,hz,(supSize_bound (well_mem_top hp hb)).mono
    (by linarith only [he,norm_nonneg (steadyInput P b)])⟩

theorem input_in_cap (hp : Model P) (hb : (b,a) ∈ optima P) : 1 + ‖a‖ ≤ (scales P).cap := by
  obtain ⟨G,D,hz,_⟩ := well_dirichlet (mem_wells_iff.mpr ⟨_,hb⟩)
  have h0 : 0 ≤ gradientLength G := Real.sqrt_nonneg _
  linarith only [h0,cap_margin hp hb hz,supSize_nonneg b]

theorem nearest_cut (hp : Model P) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∃ w ∈ Icc s t, ∃ b ∈ wells P, (t-s) * ‖y w - b‖^2 ≤ dissipation P y u s t := by
  have hc := (Metric.continuous_infDist_pt (wells P)).comp_continuousOn
    (hy.2.2.1.mono (Icc_subset_Icc hs ht))
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst) hc
  obtain ⟨b,hb,he⟩ := hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (y w)
  refine ⟨w,hw,b,hb,?_⟩
  rw [← dist_eq_norm,← he,← dt_univ hst,← smul_eq_mul,← integral_const]
  apply integral_mono_ae (integrable_const _) ((dissipation_integrable hp hy).mono_measure
    (dt_mono hs ht))
  filter_upwards [dt_ae_closed s t] with a ha
  exact (pow_le_pow_left₀ Metric.infDist_nonneg (hm ha) _).trans (state_le_pairDistSq hp _ _)

theorem dissipation_part (P : Problem g) (u : Input g) (y : Path g) (s t : ℝ) :
    dissipation P (offset s y) (offset s u) 0 (t-s) = dissipation P y u s t :=
  part_integral (fun r => pairDistSq P (y r) (u r)) s t

def account (P : Problem g) (k : ℕ) (φ : H g → ℝ) (u : Input g) (y : Path g)
    (s t : ℝ) (b c : H g) : ℝ :=
  action P u y s t - m P * (t-s) - charge φ b (steadyPrice P b) (y s) +
    charge φ c (steadyPrice P c) (y t) + k * (‖y s-b‖^2 + ‖y t-c‖^2)

theorem account_add (hp : Model P) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (hl : s ≤ l) (hlt : l ≤ t) (ht : t ≤ T) (k : ℕ) (φ : H g → ℝ)
    (b r c : H g) :
    account P k φ u y s l b r + account P k φ u y l t r c =
      account P k φ u y s t b c + 2*k*‖y l-r‖^2 := by
  unfold account
  rw [← hy.action_add hp hs hl hlt ht]
  ring

theorem short_comparison (hp : Model P) (hc : comparison P k φ) (hy : Heat P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hu : ∀ᵐ a ∂dt s t, ‖u a‖ ≤ (scales P).cap)
    (hys : inCap P (y s)) (hl : t-s ≤ 4*(k:ℝ)^2) (hb : b ∈ wells P) (hd : c ∈ wells P) :
    2 / (k:ℝ) * dissipation P y u s t ≤ account P k φ u y s t b c := by
  have h := hc _ _ _ _ _ _ (steadyTriple hp hb) (steadyTriple hp hd)
    _ hys _ ⟨sub_nonneg.mpr hst,hl⟩ _ _ (hy.part hp.geometry hs hst ht)
      ((dt_offset_zero s t).quasiMeasurePreserving.ae hu)
  rw [dissipation_part,part_cost,offset_end] at h
  exact h

end HeatRigidity
