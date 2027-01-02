module

public import RigidityProof.LayerPrice

/-!
## Absorbing the remote terminal trace in the entrance layer
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r T h s R : ℝ} {x b : H g} {y p : Path g} {u : Input g}

def wide (P : Problem g) (r : ℝ) :=
  Real.exp (-(lam g/4*r)) * (vΩ g * Pc P + Pm P) ≤ L P

theorem eventually_wide (hp : Model P) : ∀ᶠ r in atTop, wide P r := by
  have ht := (taper_tendsto (show 0 < lam g/4 from div_pos (lam_pos hp.geometry) (by norm_num))
    ).mul_const (vΩ g * Pc P + Pm P)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_le_const (L_pos hp),eventually_ge_atTop (0:ℝ)] with r hr h
  rwa [taper_right _ h,neg_mul] at hr

theorem Layer.priceLeft (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hb : LeftAt P k d r y b) (ha : Adjoint P T y p) (hw : wide P r)
    (hh : h ∈ Icc 1 (r/2)) :
    ‖p (d+h)-steadyPrice P b‖ ≤ amplitude k (A P) * Real.exp (-speed P k*(h-1)) := by
  have he := le_add_of_nonneg_right (a := d) (show (0:ℝ) ≤ h by linarith only [hh.1])
  have ht : d+h ≤ d+r := by linarith only [l.width,hh.2]
  have hT := l.cover.1.trans (sub_le_self _ l.pos.le)
  refine reverse_layer hp hk hb.1 ha l.opt.1.2.2.1 (l.delay.trans he) ht hT
    (l.cap.part he hT).1 ?_ ?_
  · intro t ht'
    have hi := hb.2 (t-d) ⟨by linarith only [ht'.1,hh.1],by linarith only [ht'.2]⟩
    rw [add_sub_cancel] at hi
    apply hi.trans
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (reach_pos hp hk).le
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg (speed_pos hp hk).le (sub_nonneg.mpr ht'.1)]
  have hs : d+r ∈ Icc 0 T := ⟨l.delay.trans (le_add_of_nonneg_right l.pos.le),hT⟩
  have hi := adjoint_cap hp ha l.opt.1.2.2.1 hs (mul_nonneg (vΩ_nonneg g)
    (zero_le_one.trans (cap_one hp))) (fun t ht' =>
      state_norm (inCap_bound (l.cap.1 _ ⟨by linarith only [ht'.1,l.width],ht'.2⟩)))
  have h₁ : BoundedBy (p (d+r)) (Pc P) := hi.mono (le_add_of_nonneg_left (adjointSizes_nonneg hp))
  have h₂ := (norm_sub_le _ _).trans (add_le_add (state_norm h₁) (well_norms hp hb.1).1)
  have h₃ : -(lam g*(d+r-(d+h))) ≤ -(lam g/4*r) + -speed P k*(h-1) := by
    have hv := (speed_le hp hk).2.1
    have hl := lam_pos hp.geometry
    linarith only [mul_le_mul_of_nonneg_left hh.2 hl.le,
      mul_le_mul_of_nonneg_right hv (show 0 ≤ h by linarith only [hh.1]),speed_pos hp hk]
  apply (mul_le_mul (Real.exp_le_exp.mpr h₃) h₂ (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [Real.exp_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem feedback_le (hp : Model P) (hb : b ∈ wells P) {v : U g} {q : H g}
    (he : v = -cut (du_le_dx hp.geometry) q) :
    ‖v-steadyInput P b‖ ≤ ‖q-steadyPrice P b‖ := by
  rw [he,(steadyTriple hp hb).feedback hp,neg_sub_neg,norm_sub_rev,← map_sub]
  exact norm_cut_le _ _

end HeatRigidity
