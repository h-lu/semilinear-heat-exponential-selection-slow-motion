module

public import RigidityProof.Segments
public import RigidityProof.Scales

/-!
## Input envelopes on the two half-lines (§2.2)

The increment lives in the stated, unweighted time L² space.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {a : U g} {b : H g} {u : Input g} {A C σ r s t : ℝ} {D : Set ℝ} {k : ℕ}

def taper (σ t : ℝ) : ℝ := Real.exp (-σ * |t|)

theorem taper_pos (σ t : ℝ) : 0 < taper σ t := Real.exp_pos _

theorem taper_le_one (hσ : 0 ≤ σ) (t : ℝ) : taper σ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (abs_nonneg _))

theorem taper_anti (t : ℝ) (hr : r ≤ σ) : taper σ t ≤ taper r t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (abs_nonneg _))

theorem taper_right (σ : ℝ) (ht : 0 ≤ t) : taper σ t = Real.exp (-σ*t) := by
  rw [taper,abs_of_nonneg ht]

theorem taper_left (σ : ℝ) (ht : t ≤ 0) : taper σ t = Real.exp (σ*t) := by
  rw [taper,abs_of_nonpos ht,neg_mul_neg]

theorem taper_tendsto (hσ : 0 < σ) : Tendsto (taper σ) atTop (𝓝 0) := by
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσ)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,taper_right _ ht,neg_mul]

theorem taper_integrable (hσ : 0 < σ) : Integrable (taper σ) volume := by
  rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  apply IntegrableOn.union
  · exact (integrableOn_exp_mul_Iic hσ 0).congr_fun
      (fun t ht => (taper_left σ ht).symm) measurableSet_Iic
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0).congr_fun
    (fun t ht => (taper_right σ (le_of_lt ht)).symm) measurableSet_Ioi

theorem taper_mem (hσ : 0 < σ) : MemLp (taper σ) 2 volume := by
  apply (memLp_two_iff_integrable_sq (show Continuous (taper σ) by unfold taper; fun_prop
    ).aestronglyMeasurable).mpr
  apply (taper_integrable (σ := σ+σ) (by positivity)).congr
  filter_upwards with t
  rw [taper,taper,sq,← Real.exp_add,neg_add,add_mul]

theorem amp_mem (hσ : 0 < σ) (C : ℝ) (D : Set ℝ) :
    MemLp (fun t => C * taper σ t) 2 (volume.restrict D) :=
  ((taper_mem hσ).const_mul C).mono_measure Measure.restrict_le_self

def amplitude (k : ℕ) (A : ℝ) : ℝ := A * (k:ℝ) ^ 3

def speed (P : Problem g) (k : ℕ) : ℝ := (scales P).rate / (k:ℝ) ^ 2

theorem speed_pos (hp : Model P) (hk : 8 ≤ k) : 0 < speed P k :=
  by
    have : 0 < k := by omega
    rw [speed,Bounds.scales_eq]
    exact div_pos (Bounds.a_pos hp) (by positivity)

theorem amp_nonneg (hA : 0 ≤ A) (k : ℕ) : 0 ≤ amplitude k A := by unfold amplitude; positivity

theorem envelope_eq (P : Problem g) (k : ℕ) (A t : ℝ) :
    A * (k:ℝ)^3 * Real.exp (-(scales P).rate * |t| / (k:ℝ)^2) =
      amplitude k A * taper (speed P k) t := by
  rw [amplitude,taper,speed,← neg_div,div_mul_eq_mul_div]

/-- Both ends use the same pointwise estimate. Measurability concerns the actual
input, with no replacement of a representative at exceptional times. -/
def Fits (D : Set ℝ) (a : U g) (C σ : ℝ) (u : Input g) : Prop :=
  AEStronglyMeasurable u (volume.restrict D) ∧
    ∀ᵐ t ∂volume.restrict D, ‖u t - a‖ ≤ C * taper σ t

theorem enveloped_iff (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) :
    enveloped P k A D b u ↔ Fits D (steadyInput P b) (amplitude k A) (speed P k) u := by
  constructor
  · rintro ⟨a,v,ha,hv,h⟩
    rw [steadyInput_eq hp ha]
    constructor
    · exact (aestronglyMeasurable_const.add hv.aestronglyMeasurable).congr
        (show (fun _ => a) + v =ᵐ[volume.restrict D] u from h.mono fun _ h => h.1.symm)
    filter_upwards [h] with t ht
    rw [ht.1,add_sub_cancel_left,← envelope_eq]
    exact ht.2
  rintro ⟨hm,hu⟩
  refine ⟨_,fun t => u t - steadyInput P b,steadyInput_mem hb,?_,?_⟩
  · exact (amp_mem (speed_pos hp hk) _ D).mono'
      (hm.sub aestronglyMeasurable_const) hu
  filter_upwards [hu] with t ht
  rw [envelope_eq]
  exact ⟨(add_sub_cancel _ _).symm,ht⟩

theorem Fits.local_mem (h : Fits D a C σ u) (hsub : Icc s t ⊆ D) :
    MemLp u 2 (dt s t) := by
  have hl : dt s t ≤ volume.restrict D := Measure.restrict_mono hsub le_rfl
  have hf : Continuous (fun r => C * taper σ r + ‖a‖) := by unfold taper; fun_prop
  apply (dt_memLp hf.continuousOn 2).mono' (h.1.mono_measure hl)
  filter_upwards [ae_mono hl h.2] with r hr
  exact (norm_le_norm_sub_add (u r) a).trans (add_le_add hr le_rfl)

theorem Fits.on_segment (h : Fits D a C σ u) (hsub : Icc s t ⊆ D) :
    ∀ᵐ r ∂dt s t, ‖u r - a‖ ≤ C * taper σ r :=
  ae_mono (Measure.restrict_mono hsub le_rfl) h.2

end HeatRigidity
