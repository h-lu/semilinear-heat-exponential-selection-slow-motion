module

public import RigidityProof.ReplayPrice

/-!
## Absolute time form of the lower bound at a cut
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {x b : H g} {s T : ℝ} {y p : Path g} {u : Input g} {W : H g → ℝ}

theorem Capped.shift (hc : Capped P u y s T) (hs : s ≤ T) :
    Capped P (offset s u) (offset s y) 0 (T-s) :=
  ⟨fun r hr => hc.1 _ (offset_range hs r hr),(dt_offset_zero s T).quasiMeasurePreserving.ae hc.2⟩

theorem memory_part (P : Problem g) (u : Input g) (y : Path g) (s T : ℝ) :
    memory P (offset s y) (offset s u) 0 (T-s) = memory P y u s T := by
  unfold memory
  rw [← part_integral (fun r => Real.exp (-(μ₀ g*(r-s))) * pairDistSq P (y r) (u r))]
  simp only [add_sub_cancel_left,sub_zero,offset]

theorem Capped.adjoint (hc : Capped P u y 0 T) (hp : Model P) (hy : Heat P T x u y) :
    ∃ p, Adjoint P T y p := by
  obtain ⟨_,_,_,_,hh⟩ := hp.backward (Bounds.Yc P)
  obtain ⟨p,_,_,ha,_⟩ := hh hy.1 hy.2.2.1 (hc.Yc hp)
  exact ⟨p,ha.adjoint hy.1⟩

theorem Segment.suffix (hy : Segment P u y s T) (hp : Model P)
    (hc : Capped P u y s T) (hb : b ∈ wells P) :
    excessValue P b (T-s) + ⟪steadyPrice P b,y s-b⟫_ℝ -
      L P * (‖y s-b‖^2 + memory P y u s T) ≤ action P u y s T - m P*(T-s) := by
  have hh := hc.shift hy.order
  obtain ⟨p,ha⟩ := hh.adjoint hp hy
  have he := suffix_price hp hy hh ha hb
  rwa [part_cost,memory_part] at he

theorem well_price_le (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hb : b ∈ wells P) (hT : 0 ≤ T) : W b ≤ excessValue P b T := by
  rw [excessValue,← hm,← EReal.coe_le_coe_iff,← hw.exit hp (hp.wells_subset_critical hm hb)]
  exact sInf_le ⟨T,hT,rfl⟩

theorem well_price_nonpos (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hb : b ∈ wells P) : W b ≤ 0 := by
  have hh := well_price_le hp hm hw hb (le_refl 0)
  simpa only [excessValue,value_zero_time,mul_zero,sub_zero] using hh

theorem Segment.charged (hy : Segment P u y s T) (hp : Model P)
    (hm : rho P = m P) (hw : ValueLimit P W) (hc : Capped P u y s T) (hb : b ∈ wells P) :
    charge W b (steadyPrice P b) (y s) - L P * (‖y s-b‖^2 + memory P y u s T) ≤
      action P u y s T - m P*(T-s) :=
  (sub_le_sub (add_le_add (well_price_le hp hm hw hb hy.1) le_rfl) le_rfl).trans
    (hy.suffix hp hc hb)

end HeatRigidity
