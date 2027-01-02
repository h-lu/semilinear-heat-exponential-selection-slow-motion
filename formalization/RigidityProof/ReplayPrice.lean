module

public import RigidityProof.TaylorControl

/-!
## Replaying a capped input from another state and replacing the initial adjoint
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {x b : H g} {T s : ℝ} {y p : Path g} {u : Input g}

theorem Capped.price (hc : Capped P u y 0 T) (hp : Model P) (hy : Heat P T x u y)
    (ha : Adjoint P T y p) (hs : s ∈ Icc 0 T) :
    BoundedBy (p s) (Pc P) := by
  have h := adjoint_cap hp ha hy.2.2.1 hs (mul_nonneg (vΩ_nonneg g)
    (zero_le_one.trans (cap_one hp))) (fun r hr =>
      state_norm (inCap_bound (hc.1 _ ⟨hs.1.trans hr.1,hr.2⟩)))
  exact h.mono (le_add_of_nonneg_left (adjointSizes_nonneg hp))

theorem Capped.Yc (hc : Capped P u y 0 T) (hp : Model P) (r : ℝ) (hr : r ∈ Icc 0 T) :
    BoundedBy (y r) (Bounds.Yc P) := (inCap_bound (hc.1 r hr)).mono (cap_le_Yc hp)

def remainder (P : Problem g) := D P / (4 * lam g)

theorem replay_price (hp : Model P) (hy : Heat P T x u y)
    (hc : Capped P u y 0 T) (ha : Adjoint P T y p) (hb : inCap P b) :
    value P T b - cost P T u y ≤ ⟪p 0,b-x⟫_ℝ + remainder P * ‖b-x‖^2 := by
  obtain ⟨z,hz,_⟩ := hp.heat_exists hy.1 b hy.2.1
  have hm {s : ℝ} (hs : s ∈ Icc 0 T) := hc.price hp hy ha hs
  obtain ⟨_,ht,v,h,hd,he⟩ := ha
  have hw : Backward hp T y p v h := ⟨ht,hd,he⟩
  have hi := hw.increment hy hz (taylor hp) (fun _ hr => hm hr) (hc.Yc hp)
    (capped_replay hp hz hb hc.2)
  simp only [sub_self,inner_zero_right,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,integral_zero,zero_div,add_zero] at hi
  have eq : P.β/2 + Pc P*(M₂ P/2) = D P/2 := by
    change _ = (P.β+Pc P*M₂ P)/2
    ring
  rw [eq] at hi
  refine (sub_le_sub (hz.value_le hp) le_rfl).trans
    (hi.trans (add_le_add le_rfl ?_))
  refine (mul_le_mul_of_nonneg_left (replay_integral hp hz hy) (half_pos (D_pos hp)).le).trans_eq ?_
  unfold remainder
  ring

theorem Bounds.L_parts (_hp : Model P) :
    1 + 2*vΩ g*cap P + Pm P + D P + 6*Cs P + Cw P + remainder P = L P := rfl

theorem Bounds.L_budget (hp : Model P) :
    2*vΩ g*cap P ≤ L P ∧ Pm P ≤ L P ∧ D P ≤ L P ∧ 6*Cs P ≤ L P ∧
    1 + Cw P + remainder P ≤ L P := by
  have hm : 0 ≤ Pm P := adjointSizes_nonneg hp
  have h := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (vΩ_nonneg g))
    (zero_le_one.trans (cap_one hp))
  have hr : 0 ≤ remainder P := div_nonneg (D_pos hp).le
    (mul_nonneg (by norm_num) (lam_pos hp.geometry).le)
  rw [← L_parts hp]
  exact ⟨by linarith [D_pos hp,Cs_pos hp,Cw_nonneg hp],
    by linarith [D_pos hp,Cs_pos hp,Cw_nonneg hp],
    by linarith [Cs_pos hp,Cw_nonneg hp],
    by linarith [D_pos hp,Cw_nonneg hp],
    by linarith [D_pos hp,Cs_pos hp]⟩

theorem cap_distance (hp : Model P) (hx : inCap P x) (hb : b ∈ wells P) :
    ‖x-b‖ ≤ L P := by
  apply (norm_sub_le x b).trans
  apply (add_le_add (state_norm (inCap_bound hx))
    (state_norm (inCap_bound (well_in_cap hp hb)))).trans
  rw [scales_eq]
  simp only
  linarith only [(L_budget hp).1]

theorem suffix_price (hp : Model P) (hy : Heat P T x u y)
    (hc : Capped P u y 0 T) (ha : Adjoint P T y p) (hb : b ∈ wells P) :
    excessValue P b T + ⟪steadyPrice P b,x-b⟫_ℝ -
      L P * (‖x-b‖^2 + memory P y u 0 T) ≤ cost P T u y - m P*T := by
  have hi := replay_price hp hy hc ha (well_in_cap hp hb)
  rw [← neg_sub x b,inner_neg_right,norm_neg] at hi
  obtain ⟨_,ht,v,h,hd,he⟩ := ha
  have hw := (segment_zero hp hy (right_mem_Icc.mpr hy.1)).price_memory hp hb hd
    (hc.Yc hp) he ht
  rw [hy.2.2.2.1] at hw
  have hh := real_inner_le_norm (steadyPrice P b - p 0) (x-b)
  rw [inner_sub_left,norm_sub_rev] at hh
  have h₀ := memory_nonneg P y u 0 T
  have h₁ := mul_le_mul_of_nonneg_right (L_budget hp).2.2.2.2
    (add_nonneg (sq_nonneg (‖x-b‖)) h₀)
  have h₂ : 0 ≤ remainder P := div_nonneg (D_pos hp).le
    (mul_nonneg (by norm_num) (lam_pos hp.geometry).le)
  unfold excessValue
  linarith only [hi,hw,hh,h₁,sq_nonneg (‖p 0-steadyPrice P b‖-‖x-b‖),h₀,
    mul_nonneg h₂ h₀,sq_nonneg (‖x-b‖)]

end HeatRigidity
