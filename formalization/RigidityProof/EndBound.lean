module

public import RigidityProof.Past
public import RigidityProof.Future

/-!
## An integrable upper bound for the absolute excess on either end

The bound depends on the prescribed amplitude and rate, the data and the
radius of the set of initial states. It is uniform in b and the increment.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {a v : U g} {x b : H g} {u : Input g} {y : Path g} {C σ R t : ℝ} {D : Set ℝ}

def baseNorm (P : Problem g) := Real.sqrt (2*m P) / gap g

theorem baseNorm_nonneg (hp : Model P) : 0 ≤ baseNorm P :=
  div_nonneg (Real.sqrt_nonneg _) (gap_pos hp.geometry).le

theorem norm_well (hp : Model P) (hb : b ∈ wells P) : ‖b‖ ≤ baseNorm P :=
  ((steadyInput_mem hb).1.norm_bound hp).trans
    (div_le_div_of_nonneg_right (optimal_input_le hp (steadyInput_mem hb)) (gap_pos hp.geometry).le)

def tailSize (P : Problem g) (C R : ℝ) :=
  R * ‖ones g‖ + baseNorm P + C / gap g + C / gap g

theorem tailSize_ge (hp : Model P) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    C / gap g ≤ tailSize P C R := by
  have hg := gap_pos hp.geometry
  have hb := baseNorm_nonneg hp
  exact le_add_of_nonneg_left (show 0 ≤ R * ‖ones g‖ + baseNorm P + C / gap g by positivity)

theorem tailSize_nonneg (hp : Model P) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ tailSize P C R :=
  (div_nonneg hC (gap_pos hp.geometry).le).trans (tailSize_ge hp hC hR)

def TailBound (P : Problem g) (D : Set ℝ) (C σ R : ℝ) (b : H g) (y : Path g) :=
  ∀ t ∈ D, ‖y t - b‖ ≤ tailSize P C R * taper (slowRate g σ) t

theorem slowRate_le (g : Geometry) (hσ : 0 < σ) : slowRate g σ ≤ σ :=
  (min_le_right _ _).trans (half_le_self hσ.le)

theorem future_tail (hp : Model P) (hb : b ∈ wells P) (hx : x ∈ initialBall g R)
    (hC : 0 ≤ C) (hσ : 0 < σ) (hu : Fits (Ici 0) (steadyInput P b) C σ u)
    (hy : future P x u y) : TailBound P (Ici 0) C σ R b y := by
  intro t ht
  refine (future_bound hp (steadyInput_mem hb).1 hC hσ hu hy ht).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (BoundedBy.norm_le hx) (norm_well hp hb))) le_rfl)
    le_rfl) (taper_pos _ _).le

theorem past_tail (hp : Model P) (hb : b ∈ wells P) (hC : 0 ≤ C) (hσ : 0 < σ)
    (hu : Fits (Iic 0) (steadyInput P b) C σ u) (hy : past P u y) :
    TailBound P (Iic 0) C σ 0 b y := by
  obtain ⟨z,hz,h⟩ := past_solution hp (steadyInput_mem hb).1 hC hσ hu
  intro t ht
  rw [past_unique hp hy hz ht]
  exact (h t ht).trans (mul_le_mul (tailSize_ge hp hC le_rfl) (taper_anti _ (slowRate_le _ hσ))
    (taper_pos _ _).le (tailSize_nonneg hp hC le_rfl))

theorem TailBound.state (h : TailBound P D C σ R b y) (hp : Model P)
    (hb : b ∈ wells P) (hC : 0 ≤ C) (hσ : 0 < σ) (hR : 0 ≤ R) (ht : t ∈ D) :
    ‖y t‖ ≤ tailSize P C R + baseNorm P :=
  (norm_le_norm_sub_add (y t) b).trans (add_le_add
    ((h _ ht).trans (mul_le_of_le_one_right (tailSize_nonneg hp hC hR)
      (taper_le_one (slowRate_pos hp.geometry hσ).le _))) (norm_well hp hb))

theorem running_input (P : Problem g) (x : H g)
    (ha : ‖a‖ ≤ R) (hv : ‖v-a‖ ≤ C) :
    |running P x v - running P x a| ≤ (R + C) * ‖v-a‖ := by
  have hc := (norm_nonneg _).trans hv
  have hr := (norm_nonneg _).trans ha
  rw [running,running,add_sub_add_right_eq_sub,← sub_div,sq_sub_sq,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← div_mul_eq_mul_div]
  exact mul_le_mul (by linarith only [norm_le_norm_sub_add v a,hv,ha,hc])
    (abs_norm_sub_norm_le _ _) (abs_nonneg _) (add_nonneg hr hc)

def densitySize (hp : Model P) (C R : ℝ) :=
  (Real.sqrt (2*m P) + C) * C +
    P.β * (baseNorm P + ‖target hp‖ + tailSize P C R) * tailSize P C R

theorem densitySize_nonneg (hp : Model P) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ densitySize hp C R := by
  have hB := baseNorm_nonneg hp
  have hY := tailSize_nonneg hp hC hR
  have hβ := hp.beta_pos
  unfold densitySize; positivity

theorem density_bound (hp : Model P) (hb : b ∈ wells P) (hC : 0 ≤ C)
    (hσ : 0 < σ) (hR : 0 ≤ R) (hu : Fits D (steadyInput P b) C σ u)
    (hy : TailBound P D C σ R b y) (hD : MeasurableSet D) :
    ∀ᵐ t ∂volume.restrict D, |density P u y t| ≤ densitySize hp C R * taper (slowRate g σ) t := by
  have hB := baseNorm_nonneg hp
  have hY := tailSize_nonneg hp hC hR
  have hβ := hp.beta_pos
  filter_upwards [hu.2,ae_restrict_mem hD] with t ht h
  have hv := ht.trans (mul_le_of_le_one_right hC (taper_le_one hσ.le _))
  have he : dist b (y t) ≤ tailSize P C R * taper (slowRate g σ) t := by
    rw [dist_comm,dist_eq_norm]
    exact hy t h
  have hd := he.trans (mul_le_of_le_one_right hY
    (taper_le_one (slowRate_pos hp.geometry hσ).le _))
  rw [density,← ((mem_optima_iff hp).mp (steadyInput_mem hb)).2,densitySize,add_mul]
  apply le_trans (abs_sub_le _ (running P b (u t)) _)
  rw [add_comm ((Real.sqrt _ + C) * C * _), abs_sub_comm (running P (y t) (u t)),
    mul_assoc _ C, mul_assoc _ (tailSize P C R)]
  exact add_le_add ((hp.running_diff (u t) (norm_well hp hb) hd).trans
    (mul_le_mul_of_nonneg_left he (by positivity)))
    ((running_input P b (optimal_input_le hp (steadyInput_mem hb)) hv).trans
      (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_left (taper_anti _ (slowRate_le _ hσ)) hC)) (by positivity)))

theorem Segment.continuous {s : ℝ} (hy : Segment P u y s t) : ContinuousOn y (Icc s t) := by
  have h : MapsTo (fun r => r - s) (Icc s t) (Icc 0 (t-s)) :=
    fun _ hr => ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 _⟩
  apply (hy.2.2.1.comp (continuousOn_id.sub continuousOn_const) h).congr
  intro r _
  simp [Function.comp,offset]

theorem future_continuous (hy : future P x u y) : ContinuousOn y (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  have he : t < t+1 := lt_add_one _
  apply ((hy _ (ht.trans he.le)).2.2.1 t ⟨ht,he.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)]
    with r hr hr' using ⟨hr,le_of_lt hr'⟩

theorem past_continuous (hp : Model P) (hy : past P u y) : ContinuousOn y (Iic 0) := by
  intro t ht
  change t ≤ 0 at ht
  have he : t-1 < t := sub_lt_self _ one_pos
  apply ((past_segment hp hy (he.le.trans ht) le_rfl).continuous t ⟨he.le,ht⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)]
    with r hr hr' using ⟨le_of_lt hr',hr⟩

theorem density_integrable (hp : Model P) (hb : b ∈ wells P) (hC : 0 ≤ C)
    (hσ : 0 < σ) (hR : 0 ≤ R) (hu : Fits D (steadyInput P b) C σ u)
    (hy : TailBound P D C σ R b y) (hD : MeasurableSet D) (hc : ContinuousOn y D) :
    IntegrableOn (density P u y) D := by
  have hz := (hc.aestronglyMeasurable hD).prodMk hu.1
  have hm := (hp.running_continuous.comp_aestronglyMeasurable hz).sub
    (aestronglyMeasurable_const (b := m P))
  apply ((taper_integrable (slowRate_pos hp.geometry hσ)).integrableOn.const_mul
    (densitySize hp C R)).mono' hm
  simpa only [Real.norm_eq_abs,density,Pi.sub_apply] using density_bound hp hb hC hσ hR hu hy hD

theorem entry_solution (hp : Model P) (hb : b ∈ wells P) (hC : 0 ≤ C)
    (hσ : 0 < σ) (hR : 0 ≤ R) (hx : x ∈ initialBall g R)
    (hu : Fits (Ici 0) (steadyInput P b) C σ u) :
    ∃ y, future P x u y ∧ (∀ z, future P x u z → EqOn z y (Ici 0)) ∧
      IntegrableOn (density P u y) (Ici 0) := by
  obtain ⟨y,hy⟩ := future_solution hp x hu
  exact ⟨y,hy,fun _ hz => future_unique hp hz hy,density_integrable hp hb hC hσ hR hu
    (future_tail hp hb hx hC hσ hu hy) measurableSet_Ici (future_continuous hy)⟩

theorem exit_solution (hp : Model P) (hb : b ∈ wells P) (hC : 0 ≤ C)
    (hσ : 0 < σ) (hu : Fits (Iic 0) (steadyInput P b) C σ u) :
    ∃ y, past P u y ∧ (∀ z, past P u z → EqOn z y (Iic 0)) ∧
      IntegrableOn (density P u y) (Iic 0) := by
  obtain ⟨y,hy,_⟩ := past_solution hp (steadyInput_mem hb).1 hC hσ hu
  exact ⟨y,hy,fun _ hz => past_unique hp hz hy,density_integrable hp hb hC hσ le_rfl hu
    (past_tail hp hb hC hσ hu hy) measurableSet_Iic (past_continuous hp hy)⟩

end HeatRigidity
