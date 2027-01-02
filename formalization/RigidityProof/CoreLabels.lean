module

public import RigidityProof.Core

/-!
## Uniform vanishing errors and the two endpoint tests
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {T R a : ℝ} {x b c : H g} {y : Path g} {u : Input g} {φ : H g → ℝ}

def leftGap (P : Problem g) (k : ℕ) (φ : H g → ℝ) (R : ℝ) (x b : H g) :=
  score P k φ R x b-correction P k φ R x

def rightGap (P : Problem g) (k : ℕ) (φ : H g → ℝ) (b : H g) := exitPrice P k b - φ b

def layerLoss (hp : Model P) (k : ℕ) (φ : H g → ℝ) (R : ℝ) (x : H g) (a T : ℝ) :=
  let r := width P k a T
  excessValue P x T - correction P k φ R x +
    max (leftError hp k R r) (rightError hp k r)

theorem succeeds.loss_zero (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R) (a : ℝ) :
    Tendsto (layerLoss hp k φ R x a) atTop (𝓝 0) := by
  have ht := width_tendsto hp hs.1 a
  have he := ((hs.limit hp hx).sub_const (correction P k φ R x)).add
    (((leftError_tendsto hp hs.1 R).comp ht).max ((rightError_tendsto hp hs.1).comp ht))
  simpa only [sub_self,max_self,add_zero] using! he

theorem succeeds.left_nonneg (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hb : b ∈ wells P) : 0 ≤ leftGap P k φ R x b :=
  sub_nonneg.mpr ((hs.correct_least hp (initial_nonneg hp.geometry hx) hx).2 ⟨b,hb,rfl⟩)

theorem succeeds.left_cont (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R) :
    ContinuousOn (leftGap P k φ R x) (wells P) :=
  (hs.score_cont_at hp (initial_nonneg hp.geometry hx) hx).sub continuousOn_const

theorem succeeds.right_nonneg (hs : succeeds P k φ) (hb : b ∈ wells P) :
    0 ≤ rightGap P k φ b := sub_nonneg.mpr (hs.below hb)

theorem succeeds.right_cont (hs : succeeds P k φ) (hp : Model P) :
    ContinuousOn (rightGap P k φ) (wells P) := (ends_defined hp k hs.1).2.1.sub hs.2.1

theorem Core.labels (l : Core P k R a T x u y) (hp : Model P)
    (hs : succeeds P k φ) (hx : x ∈ initialBall g R) :
    ∃ b ∈ wells P, ∃ c ∈ wells P,
      leftGap P k φ R x b ≤ layerLoss hp k φ R x a T ∧
      rightGap P k φ c ≤ layerLoss hp k φ R x a T ∧
      dist (y (coreLeft P k R a T)) b ≤ coreError P k a T ∧
      dist (y (coreRight P k a T)) c ≤ coreError P k a T := by
  obtain ⟨W,hw⟩ := hp.has_correction
  obtain ⟨b,hb⟩ := l.layer.left hp hs.1
  obtain ⟨c,hc⟩ := l.layer.right hp hs.1
  have hm := comparison_mean hp hs.1 hs.2.2.1
  have he := hs.eq_value hp hw
  refine ⟨b,hb.1,c,hc.1,?_,?_,?_,?_⟩
  · unfold layerLoss
    dsimp only
    rw [correction_eq hp hm hw hs he hx]
    exact (score_approx hp hm hw hs he hx l.layer l.wide hb).trans
      (add_le_add le_rfl (le_max_left _ _))
  · unfold layerLoss
    dsimp only
    rw [correction_eq hp hm hw hs he hx]
    exact (contact_approx hp hm hw hs he hx l.layer hc).trans
      (add_le_add le_rfl (le_max_right _ _))
  · rw [dist_eq_norm]
    exact hb.last (by linarith only [l.layer.width])
  rw [dist_eq_norm]
  exact (hc.last l.layer.pos.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_self _ zero_le_one)
      (neg_nonpos.mpr (speed_pos hp hs.1).le))) (reach_pos hp hs.1).le)

theorem separated_by_cost {E : Type} [MetricSpace E] {M : Set E} {f g : E → ℝ}
    (hm : IsCompact M) (hn : M.Nonempty) (hf : ContinuousOn f M) (hg : ContinuousOn g M)
    (hl : ∀ x ∈ M, 0 ≤ f x) (hr : ∀ x ∈ M, 0 ≤ g x)
    (hd : ∀ x ∈ M, f x = 0 → g x = 0 → False) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ M, ∀ y ∈ M, δ ≤ f x + g y + dist x y := by
  let F := fun z : E × E => f z.1 + g z.2 + dist z.1 z.2
  have h₁ : MapsTo Prod.fst (M ×ˢ M) M := fun _ h => h.1
  have h₂ : MapsTo Prod.snd (M ×ˢ M) M := fun _ h => h.2
  have hc : ContinuousOn F (M ×ˢ M) :=
    ((hf.comp continuous_fst.continuousOn h₁).add (hg.comp continuous_snd.continuousOn h₂)).add
      (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨⟨b,c⟩,⟨hb,hc⟩,hi⟩ := (hm.prod hm).exists_isMinOn (hn.prod hn) hc
  refine ⟨F (b,c),?_,fun x hx y hy => hi (show (x,y) ∈ M ×ˢ M from ⟨hx,hy⟩)⟩
  by_contra! h
  change f b + g c + dist b c ≤ 0 at h
  have he : b = c := dist_le_zero.mp (by linarith only [h,hl b hb,hr c hc])
  subst c
  rw [dist_self] at h
  exact hd b hb (by linarith only [h,hl b hb,hr b hb]) (by linarith only [h,hl b hb,hr b hb])

theorem succeeds.separation (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ wells P, ∀ c ∈ wells P,
      δ ≤ leftGap P k φ R x b + rightGap P k φ c + dist b c := by
  exact separated_by_cost hp.wells_compact hp.wells_nonempty (hs.left_cont hp hx)
    (hs.right_cont hp) (fun _ => hs.left_nonneg hp hx) (fun _ => hs.right_nonneg)
    (fun _ hb hl hr => Set.disjoint_left.mp hd ⟨hb,sub_eq_zero.mp hl⟩ ⟨hb,sub_eq_zero.mp hr⟩)

end HeatRigidity
