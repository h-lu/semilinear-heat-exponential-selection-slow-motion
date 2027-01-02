module

public import RigidityProof.PriceWindow

/-!
## One smoothing estimate for both alternatives and for visits
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {S T t d η : ℝ} {b x : H g} {u : Input g} {y p : Path g}
  {w : Representative g}

def WindowEstimate (hp : Model P) (S C : ℝ) : Prop :=
  ∀ {T x u y p w b t d η}, System hp T x u y p S → Represents T u p w → b ∈ wells P →
    t ∈ Icc 0 T → (1 ≤ t ∨ x = b) → 0 ≤ d → t+1+d ≤ T → 0 ≤ η →
    (∀ r ∈ Icc (spanStart t) (t+1+d), ‖y r-b‖ ≤ η) →
    traceError P y p w t b ≤ ENNReal.ofReal (C*(η+Real.exp (-backRate g*d)))

theorem trace_window (hp : Model P) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ WindowEstimate hp S C := by
  obtain ⟨A,hA,ha⟩ := price_sup hp S
  obtain ⟨B,hB,hb⟩ := local_pair hp hS
  let L := nashFactor g * (11+10*A)
  have hn := nashFactor_pos g
  have hL : 0 < L := by unfold L; positivity
  refine ⟨3*(L*B),by positivity,?_⟩
  intro T x u y p w b t d η H hw he ht hx hd hT hη hi
  let R := B*(η+Real.exp (-backRate g*d))
  have hR : 0 ≤ R := by unfold R; positivity
  have ho := hb H he ht hd hT hη hi
  have hy := state_sup H he ht hx hR
    (ho _ (left_mem_Icc.mpr ((spanStart_mem ht.1).2.trans (le_add_of_nonneg_right zero_le_one)))).1
    (fun r hr => (ho _ ⟨hr.1,hr.2.trans (le_add_of_nonneg_right zero_le_one)⟩).2)
  have hp' := ha H he ht.1 (by linarith) hR
    (fun r hr => ho _ ⟨(spanStart_mem ht.1).2.trans hr.1,hr.2⟩)
  rw [mul_assoc 3,mul_assoc L]
  refine point_error hp hw he ht (mul_nonneg hL.le hR) (hy.mono ?_) (hp'.mono ?_)
  · unfold smoothSize L
    linarith only [mul_nonneg (mul_nonneg hn.le hA) hR]
  unfold smoothSize L
  linarith only [mul_nonneg hn.le hR]

theorem trace_coarse (hp : Model P) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T x u y p w b t}, System hp T x u y p S → Represents T u p w →
      b ∈ wells P → t ∈ Icc 0 T → traceError P y p w t b ≤ ENNReal.ofReal C := by
  have hc := zero_lt_one.trans_le (cap_one hp)
  have ha : 0 ≤ Pm P := adjointSizes_nonneg hp
  refine ⟨3*(S+(cap P+Pm P)),by positivity,?_⟩
  intro T x u y p w b t H hw hb ht
  exact point_error hp hw hb ht (by positivity)
    ((H.stateBound t ht).sub ((inCap_bound (well_in_cap hp hb)).mono
      (le_add_of_nonneg_right ha)))
    ((H.adjBound t ht).sub ((triple_adjoint_bound hp (steadyTriple hp hb)).mono
      (le_add_of_nonneg_left hc.le)))

end HeatRigidity
