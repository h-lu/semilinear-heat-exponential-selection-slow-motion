module

public import RigidityProof.Envelopes

/-!
## Forward solutions and uniform exponential tails for constrained inputs
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {a : U g} {b x : H g} {u : Input g} {y z : Path g} {C σ t R : ℝ}

theorem future_solution (hp : Model P) (x : H g) (hu : Fits (Ici 0) a C σ u) :
    ∃ y, future P x u y := by
  choose! w hw _ using fun L : ℝ => fun hL : 0 ≤ L =>
    hp.heat_exists hL x (hu.local_mem (fun _ h => h.1))
  refine ⟨fun t => w t t,fun L hL => (hw L hL).congr hp.geometry EventuallyEq.rfl ?_⟩
  intro t ht
  exact ((hw L hL).restrict hp.geometry ht.1 ht.2).unique
    (hw t ht.1) hp EventuallyEq.rfl (right_mem_Icc.mpr ht.1)

theorem future_unique (hp : Model P) (hy : future P x u y) (hz : future P x u z) :
    EqOn y z (Ici 0) :=
  fun t ht => (hy t ht).unique (hz t ht) hp EventuallyEq.rfl (right_mem_Icc.mpr ht)

def slowRate (g : Geometry) (σ : ℝ) := min (gap g / 4) (σ / 2)

theorem slowRate_pos (hg : Allowed g) (hσ : 0 < σ) : 0 < slowRate g σ :=
  lt_min (div_pos (gap_pos hg) (by norm_num)) (half_pos hσ)

theorem future_bound (hp : Model P) (hb : Steady P b a) (hC : 0 ≤ C) (hσ : 0 < σ)
    (hu : Fits (Ici 0) a C σ u) (hy : future P x u y) (ht : 0 ≤ t) :
    ‖y t - b‖ ≤ (‖x-b‖ + C / gap g + C / gap g) * taper (slowRate g σ) t := by
  have hg := gap_pos hp.geometry
  have hh := div_nonneg ht zero_le_two
  have hi := half_le_self ht
  have he : ∀ᵐ r ∂dt 0 (t/2), ‖u r - a‖ ≤ C :=
    (hu.on_segment (fun _ h => h.1)).mono fun r hr =>
      hr.trans (mul_le_of_le_one_right hC (taper_le_one hσ.le _))
  have h₁ : ‖y (t/2) - b‖ ≤ ‖x-b‖ + C / gap g := by
    have h := (segment_zero hp (hy t ht) ⟨hh,hi⟩).bound hp hb hC he
    rw [(hy t ht).2.2.2.1,sub_zero] at h
    refine h.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ?_) le_rfl)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hg.le hh)) zero_le_two)
  have hl : ∀ᵐ r ∂dt (t/2) t, ‖u r - a‖ ≤ C * taper σ (t/2) := by
    filter_upwards [hu.on_segment (s := t/2) (t := t) (fun _ h => hh.trans h.1),
      dt_ae_closed (t/2) t] with r hr h
    apply hr.trans
    rw [taper_right σ (hh.trans h.1),taper_right σ hh]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr hσ.le))) hC
  have h₂ := ((segment_zero hp (hy t ht) (right_mem_Icc.mpr ht)).part hp.geometry
    hh hi le_rfl).bound hp hb (mul_nonneg hC (taper_pos _ _).le) hl
  have h₃ : Real.exp (-(gap g*(t-t/2))/2) ≤ taper (slowRate g σ) t := by
    apply le_trans _ (taper_anti t (show slowRate g σ ≤ gap g / 4 from min_le_left _ _))
    rw [taper_right _ ht]
    exact le_of_eq (congrArg Real.exp (by ring))
  have h₄ : taper σ (t/2) ≤ taper (slowRate g σ) t := by
    apply le_trans _ (taper_anti t (show slowRate g σ ≤ σ / 2 from min_le_right _ _))
    rw [taper_right _ hh,taper_right _ ht]
    exact le_of_eq (congrArg Real.exp (by ring))
  rw [add_mul,div_mul_eq_mul_div]
  apply h₂.trans
  exact add_le_add ((mul_le_mul h₃ h₁ (norm_nonneg _) (taper_pos _ _).le).trans_eq
    (mul_comm _ _)) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hC) hg.le)

end HeatRigidity
