module

public import RigidityProof.Travel

/-!
## Two upper bounds from the exact entrance and exit minima
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {φ W : H g → ℝ} {R T : ℝ} {x b : H g}

theorem score_join (hp : Model P) (hk : 8 ≤ k) (hR : 0 ≤ R) (φ : H g → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ x ∈ initialBall g R, ∀ b ∈ wells P,
      excessValue P x T - score P k φ R x b ≤
        excessValue P b (T/2) - φ b + C*taper (priceRate P k) (T/2) := by
  let A := amplitude k ((scales P).entryAmp R)
  have hA : 0 ≤ A := amp_nonneg (zero_le_one.trans (entryAmp_one hp R)) k
  have ht := tailSize_nonneg hp hA hR
  have hd := densitySize_nonneg hp hA hR
  have ha := priceRate_pos hp hk
  obtain ⟨K,hK,hl⟩ := hp.value_lipschitz _ (add_nonneg ht (baseNorm_nonneg hp))
  refine ⟨densitySize hp A R / priceRate P k + K * tailSize P A R + 1,by positivity,
    fun T hT x hx b hb => ?_⟩
  have hh := div_nonneg hT (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨u,y,hu,hy,_,he⟩ := (entry_least hp hk hR hx hb).1
  have hu' := (enveloped_iff hp hk hb).mp hu
  have hi := entry_truncation hp hb hx hA (speed_pos hp hk) hR hu' hy hh
  rw [finiteExcess_eq hp (hy _ hh),← he] at hi
  have hs := future_tail hp hb hx hA (speed_pos hp hk) hu' hy
  have h := hl hh (hs.state hp hb hA (speed_pos hp hk) hR hh)
    ((norm_well hp hb).trans (le_add_of_nonneg_left ht))
  rw [dist_eq_norm] at h
  have hv := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left (hs _ hh) hK))
  have hj := (hy _ hh).join_value hp hh
  rw [add_halves] at hj
  unfold score excessValue priceRate
  have hi' := (abs_le.mp hi).1
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at hi'
  linarith only [hi',hv,hj,taper_pos (slowRate g (speed P k)) (T/2)]

theorem succeeds.price_join (hs : succeeds P k φ) (hp : Model P) (hw : ValueLimit P W)
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ x ∈ initialBall g R,
      ∀ b ∈ entranceLabels P k φ R x, excessValue P x T - W x ≤
        excessValue P b (T/2) - φ b + C*taper (priceRate P k) (T/2) := by
  obtain ⟨C,hC,h⟩ := score_join hp hs.1 hR φ
  have hm := comparison_mean hp hs.1 hs.2.2.1
  refine ⟨C,hC,fun T ht x hx b hb => ?_⟩
  rw [← correction_eq hp hm hw hs (hs.eq_value hp hw) hx,← hb.2]
  exact h T ht x hx b hb.1

theorem succeeds.upper (hs : succeeds P k φ) (hp : Model P) (hw : ValueLimit P W)
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 8 ≤ T → ∀ x ∈ initialBall g R,
      excessValue P x T - W x ≤ C/T := by
  obtain ⟨A,hA,ha⟩ := hs.well_upper hp
  obtain ⟨B,hB,hb⟩ := hs.price_join hp hw hR
  have h := priceRate_pos hp hs.1
  refine ⟨2*A+2*|B|/priceRate P k,by positivity,fun T ht x hx => ?_⟩
  have hT : 0 < T := by linarith
  obtain ⟨b,hb'⟩ := hs.entrance_nonempty hp hR hx
  refine (hb T hT.le x hx b hb').trans ((add_le_add
    (ha (T/2) (by linarith) b hb'.1) (taper_div h hT le_rfl)).trans_eq ?_)
  ring

theorem succeeds.match_upper (hs : succeeds P k φ) (hp : Model P) (hw : ValueLimit P W)
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ x ∈ initialBall g R,
      (entranceLabels P k φ R x ∩ exitLabels P k φ).Nonempty →
      excessValue P x T - W x ≤ C*Real.exp (-(priceRate P k/2)*T) := by
  obtain ⟨B,hB,hb⟩ := hs.price_join hp hw hR
  refine ⟨|exitConstant hp k| + B,by positivity,?_⟩
  rintro T ht x hx ⟨b,hb',hz⟩
  have he := exit_upper hp hs.1 hz.1 (div_nonneg ht (show (0:ℝ) ≤ 2 by norm_num))
  rw [hz.2] at he
  refine (hb T ht x hx b hb').trans ?_
  rw [show -(priceRate P k/2)*T = -priceRate P k*(T/2) by ring,
    ← taper_right _ (div_nonneg ht (show (0:ℝ) ≤ 2 by norm_num))]
  linarith only [he,mul_le_mul_of_nonneg_right (le_abs_self (exitConstant hp k))
    (taper_pos (priceRate P k) (T/2)).le]

end HeatRigidity
