module

public import RigidityProof.LayerLabels

/-!
## From finite state layers to the prescribed adjoint envelope
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r T h t s : ℝ} {x b : H g} {y p : Path g} {u : Input g}

theorem reverse_layer (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P)
    (ha : Adjoint P T y p) (hc : ContinuousOn y (Icc 0 T))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hy : ∀ r ∈ Icc s t, inCap P (y r))
    (he : ∀ r ∈ Icc s t, ‖y r-b‖ ≤
      reach P k * Real.exp (-speed P k*h) * Real.exp (speed P k*(r-s)))
    (hw : Real.exp (-(lam g*(t-s))) * ‖p t-steadyPrice P b‖ ≤ L P * Real.exp (-speed P k*h)) :
    ‖p s-steadyPrice P b‖ ≤ amplitude k (A P) * Real.exp (-speed P k*h) := by
  obtain ⟨_,_,v,l,hd,hq⟩ := ha
  have hl := hc.mono (Icc_subset_Icc hs ht)
  have hi := backward_bound hp hb hst (hd.restrict hs ht) hl
    (fun r hr => (inCap_bound (hy _ hr)).mono (cap_le_Yc hp))
    (ae_mono (dt_mono hs ht) hq)
  let C := reach P k * Real.exp (-speed P k*h)
  have hC : 0 ≤ C := mul_nonneg (reach_pos hp hk).le (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left
    (shift_exp_integral hst (half_pos (lam_pos hp.geometry))) hC
  rw [one_div_div,← integral_const_mul] at hh
  have hh' : (∫ r, Real.exp (-(lam g*(r-s)))*‖y r-b‖ ∂dt s t) ≤ C*(2/lam g) := by
    refine le_trans ?_ hh
    apply integral_mono_ae (shift_weight ((hl.sub continuousOn_const).norm.integrableOn_Icc))
      (Continuous.integrableOn_Icc (by fun_prop))
    filter_upwards [dt_ae_closed s t] with r hr
    refine (mul_le_mul_of_nonneg_left (he r hr) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (speed_le hp hk).2.1 (sub_nonneg.mpr hr.1)]
  refine hi.trans ((add_le_add hw (mul_le_mul (L_budget hp).2.2.1 hh'
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (L_pos hp).le)).trans ?_)
  have hj := mul_le_mul_of_nonneg_right (one_le_pow₀ (index_one hk) (n := 3))
    (mul_nonneg (L_pos hp).le (Real.exp_pos (-speed P k*h)).le)
  unfold A amplitude C reach
  simp only [div_eq_mul_inv] at *
  linarith only [hj]

theorem Layer.priceRight (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hb : RightAt P k T r y b) (ha : Adjoint P T y p) (hh : h ∈ Icc 0 r) :
    ‖p (T-h)-steadyPrice P b‖ ≤ amplitude k (A P) * Real.exp (-speed P k*h) := by
  have hs : d ≤ T-h := by linarith only [l.width,l.span,hh.2]
  refine reverse_layer hp hk hb.1 ha l.opt.1.2.2.1 (l.delay.trans hs)
    (sub_le_self _ hh.1) le_rfl (l.cap.part hs le_rfl).1 ?_ ?_
  · intro a ha'
    have hi := hb.2 (T-a) ⟨sub_nonneg.mpr ha'.2,by linarith only [ha'.1,hh.2]⟩
    rw [sub_sub_cancel] at hi
    rw [mul_assoc,← Real.exp_add,show -speed P k*h + speed P k*(a-(T-h)) =
      -speed P k*(T-a) by ring]
    exact hi
  rw [ha.2.1,zero_sub,norm_neg,sub_sub_cancel,mul_comm (L P)]
  have hv := (speed_le hp hk).2.1
  apply mul_le_mul _ ((well_norms hp hb.1).1.trans (L_budget hp).2.1)
    (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hv,lam_pos hp.geometry]) hh.1)

end HeatRigidity
