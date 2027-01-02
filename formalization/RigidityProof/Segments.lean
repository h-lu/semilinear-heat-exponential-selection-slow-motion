module

public import RigidityProof.Definitions

/-!
## Finite pieces in absolute time

The initial trace of every restricted piece is the reached state. No condition
is imposed on its final value.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b : H g} {u w : Input g} {y z : Path g}
  {s t a r T M : ℝ}

theorem input_stability (hp : Model P)
    (hy : Heat P T x u y) (hz : Heat P T b w z) (ht : t ∈ Icc 0 T)
    (hM : 0 ≤ M) (hu : ∀ᵐ r ∂dt 0 t, ‖u r - w r‖ ≤ M) :
    ‖y t - z t‖ ≤ Real.exp (-(gap g*t)/2) * ‖x-b‖ + M / gap g := by
  have hg := gap_pos hp.geometry
  have ha := hy.stability hz hp ht
  have hc := (norm_sq_integrable (hy.2.1.sub hz.2.1)).mono_measure (dt_mono le_rfl ht.2)
  have hi : (∫ r, Real.exp (gap g*r)*(‖u r - w r‖^2/gap g) ∂dt 0 t) ≤
      ∫ r, Real.exp (gap g*r)*(M^2/gap g) ∂dt 0 t := by
    apply integral_mono_ae (weighted_integrable _ (hc.div_const _))
      (weighted_integrable _ (integrable_const _))
    filter_upwards [hu] with r hr
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) hg.le) (Real.exp_pos _).le
  rw [growth_integral hg ht.1] at hi
  apply le_of_sq_le_sq _ (by positivity)
  have he : Real.exp (gap g*t) * (Real.exp (-(gap g*t)/2) * ‖x-b‖)^2 = ‖x-b‖^2 := by
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,← mul_assoc,← Real.exp_add,
      show gap g*t + (-(gap g*t)/2 + -(gap g*t)/2) = 0 by ring,Real.exp_zero,one_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (gap g*t))
  rw [add_sq,mul_add,mul_add,he,div_pow]
  have hpos : 0 ≤ Real.exp (gap g*t) *
      (2*(Real.exp (-(gap g*t)/2)*‖x-b‖)*(M/gap g)) := by positivity
  linarith only [ha,hi,hpos,show 0 ≤ M^2/gap g^2 by positivity]

def Segment (P : Problem g) (u : Input g) (y : Path g) (s t : ℝ) :=
  Heat P (t-s) (y s) (offset s u) (offset s y)

theorem Segment.exists (hp : Model P) (hst : s ≤ t) (x : H g) (hu : MemLp u 2 (dt s t)) :
    ∃ y, Segment P u y s t ∧ y s = x := by
  obtain ⟨w,hw,_⟩ := hp.heat_exists (sub_nonneg.mpr hst) x
    (hu.comp_measurePreserving (dt_offset_zero s t))
  let y := offset (-s) w
  have he : offset s y = w := by ext1; simp [y,offset]
  have hx : y s = x := by simpa [y,offset] using hw.2.2.2.1
  exact ⟨y,by rw [Segment,hx,he]; exact hw,hx⟩

theorem Segment.order (hy : Segment P u y s t) : s ≤ t := sub_nonneg.mp hy.1

theorem Segment.part (hy : Segment P u y s t) (hg : Allowed g) (hs : s ≤ a) (ha : a ≤ r)
    (hr : r ≤ t) : Segment P u y a r := by
  have h := Heat.part hy hg (sub_nonneg.mpr hs) (sub_le_sub_right ha s)
    (sub_le_sub_right hr s)
  have he {E : Type} (f : ℝ → E) : offset (a-s) (offset s f) = offset a f := by
    ext1; simp [offset,← add_assoc]
  rw [sub_sub_sub_cancel_right,offset_end,he,he] at h
  exact h

theorem Segment.contract (hy : Segment P u y s t) (hz : Segment P w z s t)
    (hp : Model P) (hu : u =ᵐ[dt s t] w) :
    dist (y t) (z t) ≤ Real.exp (-(gap g*(t-s))) * dist (y s) (z s) := by
  have h := Heat.contract hy hz hp (right_mem_Icc.mpr hy.1)
    ((dt_offset_zero s t).quasiMeasurePreserving.ae hu)
  simpa only [offset_end] using h

theorem Segment.nonexpansive (hy : Segment P u y s t) (hz : Segment P u z s t)
    (hp : Model P) : dist (y t) (z t) ≤ dist (y s) (z s) := by
  simpa only [offset_end] using Heat.nonexpansive hy hz hp (right_mem_Icc.mpr hy.1)

theorem Segment.bound (hy : Segment P u y s t) (hp : Model P)
    {v : U g} (hb : Steady P b v) (hM : 0 ≤ M) (hu : ∀ᵐ r ∂dt s t, ‖u r - v‖ ≤ M) :
    ‖y t - b‖ ≤ Real.exp (-(gap g*(t-s))/2) * ‖y s-b‖ + M / gap g := by
  have h := input_stability hp hy (hb.heat hp.geometry hy.1) (right_mem_Icc.mpr hy.1) hM
    ((dt_offset_zero s t).quasiMeasurePreserving.ae hu)
  simpa only [offset_end] using h

theorem segment_zero (hp : Model P) (hy : Heat P T x u y) (ht : t ∈ Icc 0 T) :
    Segment P u y 0 t := by
  rw [Segment,zero_offset,zero_offset,sub_zero,hy.2.2.2.1]
  exact hy.restrict hp.geometry ht.1 ht.2

theorem past_segment (hp : Model P) (h : past P u y) (hs : s ≤ t) (ht : t ≤ 0) :
    Segment P u y s t := by
  have hh : Segment P u y s 0 := by
    simpa only [Segment,zero_sub,neg_neg] using h.2 (-s) (neg_nonneg.mpr (hs.trans ht))
  exact hh.part hp.geometry le_rfl hs ht

end HeatRigidity
