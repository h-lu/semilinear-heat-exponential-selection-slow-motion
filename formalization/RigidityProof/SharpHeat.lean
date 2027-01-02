module

public import RigidityProof.GaussianUpper

/-!
## Sharp free heat estimate with the eigenvalue and constant in Appendix B.1
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T ε : ℝ} {x : H g} {y : Path g}

namespace Gaussian

theorem comparison (hg : Allowed g) (hy : LinearHeat T x 0 y) (hx : Positive x)
    (z : Space g) (he : 0 < ε) :
    ⟪y T,kernel z ε⟫_ℝ ≤ ⟪x,kernel z (T+ε)⟫_ℝ := by
  have h := lt_add_of_pos_right T he
  have hc : ContinuousOn (fun r => kernel z (T+ε-r)) (Icc 0 T) :=
    field_time_cont (fun r => (K_smooth z (T+ε-r)).continuous) (K_cont z h)
  have hh := closed_trace_bound (hy.continuous.inner (𝕜 := ℝ) hc)
    (integrable_const (0:ℝ)) hy.nonneg
  simp only [hy.initial,add_sub_cancel_left,sub_zero,integral_zero] at hh
  refine sub_nonpos.mp (hh ?_)
  intro a ha ha'
  obtain ⟨v,l,hd,hv⟩ := hy.strong a ha ha'
  have hi := hd.primitive.inner_integral (kernel_primitive z h) ha'.le
  rw [add_sub_cancel_left] at hi
  rw [← hi]
  apply integral_nonpos_of_ae
  filter_upwards [hd.2.2.2,hv,dt_ae_closed a T] with r hr hv' ht
  rw [hv',Pi.zero_apply,add_zero]
  exact kernel_flux hg hr (hy.positive_free hg hx ⟨ha.le.trans ht.1,ht.2⟩) z
    (sub_pos.mpr (ht.2.trans_lt h))

theorem ultracontract (hg : Allowed g) (hy : LinearHeat T x 0 y) (hx : Positive x) (ht : 0 < T) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ factor g T * mass x := by
  apply recover_upper (mul_nonneg (factor_pos g ht).le (mass_nonneg x))
  intro ε he z
  rw [real_inner_comm]
  refine (comparison hg hy hx z he).trans (hx.inner_upper ?_)
  filter_upwards [field_ae (hf := (K_smooth z (T+ε)).continuous)] with v hv
  rw [kernel,hv]
  exact (K_le _ _ (add_pos ht he)).trans (Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (by positivity))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two))

end Gaussian

theorem free_decay (hg : Allowed g) (hy : LinearHeat T x 0 y) :
    ‖y T‖ ≤ Real.exp (-(firstRate g*T)) * ‖x‖ := by
  have h := weighted_trace_bound (k := 2*firstRate g) hy.continuous hy.nonneg
    (integrable_const (0:ℝ)) (by
      intro s hs ht
      obtain ⟨v,l,hd,hv⟩ := hy.strong s hs ht
      refine ⟨v,hd.primitive,?_⟩
      filter_upwards [hd.2.2.2,hv] with r hr he
      rw [he,Pi.zero_apply,add_zero]
      linarith only [sharp_energy hg hr])
  simp only [hy.initial,mul_zero,integral_zero] at h
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,
    show firstRate g*T + firstRate g*T = 2*firstRate g*T by ring,mul_comm]
  exact sub_nonpos.mp h

theorem free_second_half (hg : Allowed g) (hy : LinearHeat T x 0 y) :
    LinearHeat (T/2) (y (T/2)) 0 (offset (T/2) y) := by
  have h : Heat (pureHeat g) (T/2 + T/2) x 0 y := by rw [add_halves]; exact hy.free hg
  have ht := div_nonneg hy.nonneg zero_le_two
  exact (h.after hg ht ht).homogeneous hg

theorem free_estimate (hg : Allowed g) (hy : LinearHeat T x 0 y) (hx : Positive x) (ht : 0 < T) :
    ‖y T‖ ≤ kernelBound g T * mass x := by
  have h := free_second_half hg hy
  have he := (hy.restrict (half_pos ht).le (half_le_self ht.le)).symmetric h
  have ha := free_decay hg h
  simp only [offset,add_halves] at he ha
  rw [real_inner_self_eq_norm_sq] at he
  have hi := he.le.trans (hx.inner_upper (Gaussian.ultracontract hg hy hx ht))
  have hb : ‖y (T/2)‖ ≤ (4*Real.pi*T)^(-(g.n:ℝ)/4) * mass x := by
    have hm := mass_nonneg x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq (_ ^ (_:ℝ)),← Real.rpow_add (by positivity),
      show -(g.n:ℝ)/4 + -(g.n:ℝ)/4 = -(g.n:ℝ)/2 by ring,sq (mass x),← mul_assoc _ (mass x)]
    exact hi
  refine ha.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_)
  rw [kernelBound,show -(firstRate g*(T/2)) = -firstRate g*T/2 by ring]
  ring

end HeatRigidity
