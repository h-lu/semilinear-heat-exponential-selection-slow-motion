module

public import RigidityProof.Normalization

/-!
## Identification of the attained correction when the price equals W
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r T R : ℝ} {x b : H g} {y : Path g} {u : Input g}
  {W φ : H g → ℝ}

theorem gap_tendsto (hm : rho P = m P) (hw : ValueLimit P W) (x : H g) :
    Tendsto (fun T => excessValue P x T-W x) atTop (𝓝 0) := by
  simpa only [sub_self] using (value_tendsto hm hw x).sub_const (W x)

theorem eventually_layer (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) (hx : x ∈ initialBall g R) (hr : 2 ≤ r) :
    ∀ᶠ T : ℝ in atTop, ∀ u y, Optimal P T x u y → Layer P k (delay g R) r T x u y := by
  have ht := (gap_tendsto hm hw x).const_mul (k:ℝ)
  rw [mul_zero] at ht
  have hl := mul_pos (zero_lt_one.trans_le (mass_one hp hk)) (Real.exp_pos (-(depthRate P k*r)))
  filter_upwards [ht.eventually_le_const hl,eventually_ge_atTop (delay g R+3*r)] with T h hT
  exact fun _ _ ho => middle_layer hp hm hw hk hc ho hx hr hT h

theorem correction_eq (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hs : succeeds P k φ) (he : EqOn φ W (wells P))
    (hx : x ∈ initialBall g R) : correction P k φ R x = W x := by
  have hl := value_le_correction hp hm hw hs.1 he hx
  have hc := comparison_congr he hs.2.2.1
  refine le_antisymm ?_ hl
  have ht := (leftError_tendsto hp hs.1 R).const_add (W x)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_wide hp] with r hr hw'
  apply ge_of_tendsto ((value_tendsto hm hw x).add_const (leftError hp k R r))
  filter_upwards [eventually_layer hp hm hw hs.1 hc hx hr,eventually_ge_atTop (0:ℝ)] with T h hT
  obtain ⟨u,y,ho,_⟩ := hp.optimal_exists hT x
  have h' := h u y ho
  obtain ⟨b,hb⟩ := h'.left hp hs.1
  have hi := (hs.correct_least hp (initial_nonneg hp.geometry hx) hx).2 ⟨b,hb.1,rfl⟩
  refine hi.trans ?_
  rw [score,he hb.1]
  exact h'.entry hp hm hw hs.1 hx hb hw'

theorem score_approx (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hs : succeeds P k φ) (he : EqOn φ W (wells P)) (hx : x ∈ initialBall g R)
    (l : Layer P k (delay g R) r T x u y) (hr : wide P r)
    (hb : LeftAt P k (delay g R) r y b) :
    score P k φ R x b - correction P k φ R x ≤
      (excessValue P x T - W x) + leftError hp k R r := by
  rw [correction_eq hp hm hw hs he hx,score,he hb.1]
  have hi := l.entry hp hm hw hs.1 hx hb hr
  unfold score at hi
  linarith only [hi]

theorem contact_approx (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hs : succeeds P k φ) (he : EqOn φ W (wells P)) (hx : x ∈ initialBall g R)
    (l : Layer P k d r T x u y) (hb : RightAt P k T r y b) :
    exitPrice P k b - φ b ≤ (excessValue P x T - W x) + rightError hp k r := by
  rw [he hb.1]
  exact l.valueExit hp hm hw hs.1 hx hb

end HeatRigidity
