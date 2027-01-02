module

public import RigidityProof.LeftPrice

/-!
## Pointwise input constraints on increasing finite windows
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r T h t R : ℝ} {x b : H g} {y : Path g} {u : Input g}

theorem entry_amplitude (hp : Model P) (hk : 8 ≤ k) (R : ℝ) (ht : 0 ≤ t) :
    (amplitude k (A P) + U₀ P R + L P) * Real.exp (-speed P k*(t-(Bounds.delay g R+1))) ≤
      amplitude k ((scales P).entryAmp R) * taper (speed P k) t := by
  have h₁ := one_le_pow₀ (index_one hk) (n := 3)
  have h₂ := mul_le_mul_of_nonneg_right (speed_le hp hk).2.2
    (add_nonneg (delay_nonneg g R) zero_le_one)
  have h₃ := U₀_nonneg hp R
  have h₄ := L_pos hp
  have h₅ := zero_le_one.trans (A_one hp)
  have h₆ : amplitude k (A P) + U₀ P R + L P ≤ (A P + U₀ P R + L P)*(k:ℝ)^3 := by
    unfold amplitude
    linarith only [mul_le_mul_of_nonneg_left h₁ (add_nonneg h₃ h₄.le)]
  have h₇ := Real.exp_le_exp.mpr (show -speed P k*(t-(Bounds.delay g R+1)) ≤
    a P*(Bounds.delay g R+1) + -speed P k*t by linarith only [h₂])
  refine (mul_le_mul h₆ h₇ (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [taper_right _ ht,Real.exp_add,amplitude,scales_eq]
  dsimp only
  ring

theorem Layer.inputLeft (l : Layer P k (Bounds.delay g R) r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hx : x ∈ initialBall g R) (hb : LeftAt P k (Bounds.delay g R) r y b) (hw : wide P r) :
    ∀ᵐ t ∂dt 0 (Bounds.delay g R+r/2), ‖u t-steadyInput P b‖ ≤
      amplitude k ((scales P).entryAmp R) * taper (speed P k) t := by
  have hR := initial_nonneg hp.geometry hx
  obtain ⟨_,_,hh⟩ := hp.optimal_system hR
  obtain ⟨p,hs⟩ := hh hx l.opt
  have ht : Bounds.delay g R+r/2 ≤ T := by linarith only [l.width,l.span]
  have hl := dt_mono (le_refl 0) ht
  filter_upwards [dt_ae_closed 0 (Bounds.delay g R+r/2),ae_mono hl hs.input,
    ae_mono hl (entry_input hp l.opt hx hR)] with t h he hu
  have ha := U₀_nonneg hp R
  have hL := L_pos hp
  apply le_trans _ (entry_amplitude hp hk R h.1)
  by_cases h' : t ≤ Bounds.delay g R+1
  · have hi := (norm_sub_le _ _).trans (add_le_add hu ((well_norms hp hb.1).2.trans (L_budget hp).2.1))
    have ha' := amp_nonneg (zero_le_one.trans (A_one hp)) k
    have hd := Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (speed_pos hp hk).le) (sub_nonpos.mpr h'))
    refine hi.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hd))
    linarith only [ha']
  have hi := l.priceLeft hp hk hb hs.adj hw (h := t-Bounds.delay g R)
    ⟨by linarith only [h'],by linarith only [h.2]⟩
  rw [add_sub_cancel,sub_sub] at hi
  exact (feedback_le hp hb.1 he).trans (hi.trans (mul_le_mul_of_nonneg_right
    (by linarith only [ha,hL]) (Real.exp_pos _).le))

theorem Layer.inputRight (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hx : BoundedBy x R) (hb : RightAt P k T r y b) :
    ∀ᵐ t ∂dt (-r/2) 0, ‖offset T u t-steadyInput P b‖ ≤
      amplitude k (scales P).exitAmp * taper (speed P k) t := by
  obtain ⟨_,_,hh⟩ := hp.optimal_system (initial_nonneg hp.geometry hx)
  obtain ⟨p,hs⟩ := hh hx l.opt
  have ht : 0 ≤ T + -r/2 := by linarith only [l.width,l.cover.2.2]
  have he := (dt_offset T (-r/2) 0).quasiMeasurePreserving.ae
    (ae_mono (dt_mono ht (show T+0 ≤ T by simp)) hs.input)
  filter_upwards [dt_ae_closed (-r/2) 0,he] with t h he'
  have hi := l.priceRight hp hk hb hs.adj (h := -t)
    ⟨neg_nonneg.mpr h.2,by linarith only [h.1,l.width]⟩
  rw [sub_neg_eq_add,neg_mul_neg] at hi
  rw [taper_left _ h.2]
  exact (feedback_le hp hb.1 he').trans hi

end HeatRigidity
