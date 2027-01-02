module

public import RigidityProof.LayerCost

/-!
## Uniform errors in the two finite label tests
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r R T : ℝ} {x b : H g} {u : Input g} {y : Path g} {W ψ : H g → ℝ}

def leftError (hp : Model P) (k : ℕ) (R r : ℝ) :=
  capReplay hp * (reach P k * Real.exp (-speed P k*(r/2-1))) +
    entryConstant hp k R * taper (priceRate P k) (delay g R+r/2)

def rightError (hp : Model P) (k : ℕ) (r : ℝ) :=
  (capReplay hp + L P + (k + L P)*L P) * (reach P k * Real.exp (-speed P k*(r/2))) +
    exitConstant hp k * taper (priceRate P k) (r/2)

theorem exp_neg_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r => Real.exp (-c*r)) atTop (𝓝 0) :=
  (taper_tendsto hc).congr' ((eventually_ge_atTop _).mono fun _ h => taper_right _ h)

theorem half_tendsto : Tendsto (fun r : ℝ => r/2) atTop atTop :=
  tendsto_id.atTop_div_const two_pos

theorem leftError_tendsto (hp : Model P) (hk : 8 ≤ k) (R : ℝ) :
    Tendsto (leftError hp k R) atTop (𝓝 0) := by
  have h := (exp_neg_tendsto (speed_pos hp hk)).comp (tendsto_atTop_add_const_right _ (-1) half_tendsto)
  have ht := (taper_tendsto (priceRate_pos hp hk)).comp (tendsto_atTop_add_const_left _ (delay g R) half_tendsto)
  simpa only [mul_zero,add_zero] using!
    ((h.const_mul (reach P k)).const_mul (capReplay hp)).add (ht.const_mul (entryConstant hp k R))

theorem rightError_tendsto (hp : Model P) (hk : 8 ≤ k) :
    Tendsto (rightError hp k) atTop (𝓝 0) := by
  have h := (exp_neg_tendsto (speed_pos hp hk)).comp half_tendsto
  have ht := (taper_tendsto (priceRate_pos hp hk)).comp half_tendsto
  simpa only [mul_zero,add_zero] using! ((h.const_mul (reach P k)).const_mul
    (capReplay hp + L P + ((k:ℝ) + L P)*L P)).add (ht.const_mul (exitConstant hp k))

theorem Layer.entry (l : Layer P k (Bounds.delay g R) r T x u y)
    (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hx : x ∈ initialBall g R) (hb : LeftAt P k (Bounds.delay g R) r y b)
    (hr : wide P r) :
    score P k W R x b ≤ excessValue P x T + leftError hp k R r := by
  have he := l.leftCost hp hk hx hb hr
  have hl := hb.2 (r/2) ⟨by linarith only [l.width],by linarith only [l.width]⟩
  have hi := well_price_le hp hm hw hb.1 (show 0 ≤ T-(Bounds.delay g R+r/2) by
    linarith only [l.span,l.width])
  dsimp only at he
  unfold score leftError
  linarith only [he,hi,mul_le_mul_of_nonneg_left hl (capReplay_nonneg hp)]

theorem Layer.exit (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hx : BoundedBy x R) (hb : RightAt P k T r y b) (z : ℝ)
    (ha : z - charge ψ b (steadyPrice P b) (y (T-r/2)) -
      (k+L P)*‖y (T-r/2)-b‖^2 ≤ action P u y 0 (T-r/2) - m P*(T-r/2)) :
    exitPrice P k b - ψ b ≤ excessValue P x T - z + rightError hp k r := by
  let X := y (T-r/2)-b
  have h₀ := L_pos hp
  have h₁ : d ≤ T-r/2 := by linarith only [l.span,l.width]
  have h₂ : T-r/2 ≤ T := sub_le_self _ (half_pos l.pos).le
  have h₃ : ‖X‖ ≤ L P := cap_distance hp (l.cap.1 _ ⟨h₁,h₂⟩) hb.1
  have h₄ : ‖X‖ ≤ reach P k * Real.exp (-speed P k*(r/2)) :=
    hb.2 _ ⟨(half_pos l.pos).le,by linarith only [l.width]⟩
  have h₅ : ⟪steadyPrice P b,X⟫_ℝ ≤ L P*‖X‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((well_norms hp hb.1).1.trans (L_budget hp).2.1) (norm_nonneg _))
  have h₆ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ((k:ℝ)+L P)*‖X‖ by positivity)
  have h₇ := mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ capReplay hp + L P + ((k:ℝ)+L P)*L P by have := capReplay_nonneg hp; positivity)
  have hi := l.rightCost hp hk hx hb
  have he := optimal_split hp l.opt ⟨l.delay.trans h₁,h₂⟩
  unfold charge at ha
  unfold rightError
  unfold X at h₅ h₆ h₇
  linarith only [hi,he,ha,h₅,h₆,h₇]


theorem Layer.steadyExit (l : Layer P k 0 r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hc : comparison P k ψ) (hx : x ∈ wells P) (hb : RightAt P k T r y b) :
    exitPrice P k b - ψ b ≤ excessValue P x T - ψ x + rightError hp k r := by
  refine l.exit hp hk (inCap_bound (well_in_cap hp hx)) hb _ ?_
  have hs : T-r/2 ∈ Icc 0 T := ⟨by linarith only [l.width,l.span],by linarith only [l.width]⟩
  have hi := extended_comparison hp hk hc l.opt.1 le_rfl hs.1 hs.2 (l.cap.part le_rfl hs.2) hx hb.1
  have ha := (mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)) (dissipation_nonneg ..)).trans hi
  rw [account,sub_zero,l.opt.1.2.2.2.1,charge,sub_self,inner_zero_right,norm_zero] at ha
  linarith only [ha,mul_nonneg (L_pos hp).le (sq_nonneg (‖y (T-r/2)-b‖))]

theorem Layer.valueExit (l : Layer P k d r T x u y) (hp : Model P)
    (hm : rho P = m P) (hw : ValueLimit P W) (hk : 8 ≤ k)
    (hx : BoundedBy x R) (hb : RightAt P k T r y b) :
    exitPrice P k b - W b ≤ excessValue P x T - W x + rightError hp k r := by
  refine l.exit hp hk hx hb _ ?_
  have hs : T-r/2 ∈ Icc d T := ⟨by linarith only [l.width,l.span],by linarith only [l.width]⟩
  have hi := value_anchor hp hm hw l.opt.1 ⟨l.delay.trans hs.1,hs.2⟩ (l.cap.1 _ hs) hb.1
  unfold Anchor at hi
  linarith only [hi,mul_nonneg (positive_index hk).le (sq_nonneg (‖y (T-r/2)-b‖))]

end HeatRigidity
