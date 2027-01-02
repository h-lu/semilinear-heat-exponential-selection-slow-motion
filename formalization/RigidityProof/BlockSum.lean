module

public import RigidityProof.FarEndpoint

/-!
## Summing consecutive contractions with a condition on the next start
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton

namespace Coercive

variable {W : H g → ℝ} {A B C D S R L T M a d K s t δ μ ε τ η : ℝ}
  {x b c : H g} {hp : Model P} {X Y : ℝ → E g}
  {G y z p q : Path g} {u v : Input g}

variable {κ : ℝ} {n : ℕ}

def contraction (P : Problem g) (W : H g → ℝ) (κ C L : ℝ) (x : H g)
    (u : Input g) (y : Path g) :=
  Metric.infDist (y L) (wells P)^2 + κ*dissipation P y u 0 L ≤
    Metric.infDist x (wells P)^2/2 + C*HeatSelection.defect P W u y 0 L

theorem BoundedArc.after (h : BoundedArc P S (s+t) x u y) (hp : Model P)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : BoundedArc P S t (y s) (offset s u) (offset s y) := by
  simpa only [add_sub_cancel_left] using h.part hp hs (le_add_of_nonneg_right ht) le_rfl

theorem contraction.add (h : contraction P W κ C s x u y)
    (hy : BoundedArc P S (s+t) x u y) (hp : Model P) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h' : contraction P W κ C t (y s) (offset s u) (offset s y)) :
    contraction P W κ C (s+t) x u y := by
  have hi := le_add_of_nonneg_right (a := s) ht
  have h₁ := hy.heat.defect_add hp W le_rfl hs hi le_rfl
  rw [defect_part _ _ _ _ s (s+t),add_sub_cancel_left] at h₁
  have h₂ := dissipation_add hp hy.heat le_rfl hs hi le_rfl
  rw [← dissipation_part _ _ _ s (s+t),add_sub_cancel_left] at h₂
  unfold contraction at *
  rw [← h₁,← h₂]
  change Metric.infDist (y (s+t)) (wells P)^2+_ ≤ _ at h'
  linarith only [h,h',sq_nonneg (Metric.infDist (y s) (wells P))]

theorem sum_blocks (hp : Model P) (hw : ValueLimit P W)
    (hκ : 0 < κ) (hC : 0 < C) (hL : 0 ≤ L) (hn : 1 ≤ n)
    (hy : BoundedArc P S (n*L) x u y)
    (h : ∀ {b : H g} {v : Input g} {z : Path g}, BoundedArc P S L b v z →
      (b = x ∨ Metric.infDist b (wells P)^2 ≤
        Metric.infDist x (wells P)^2/2 + C*HeatSelection.defect P W u y 0 (n*L)) →
      contraction P W κ C L b v z) :
    contraction P W κ C (n*L) x u y := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,one_mul] at hy ⊢
    exact h hy (Or.inl rfl)
  | succ j hj ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hy h ⊢
    have ht : 0 ≤ (j:ℝ)*L := by positivity
    have hi := le_add_of_nonneg_right (a := (j:ℝ)*L) hL
    have he := add_le_add_right (mul_le_mul_of_nonneg_left
      (hy.heat.defect_le hp hw le_rfl ht hi le_rfl) hC.le)
      (Metric.infDist x (wells P)^2/2)
    have hv := ih (hy.restrict hp ht hi)
      (fun hz hh => h hz (hh.imp_right fun h' => h'.trans he))
    refine hv.add hy hp ht hL (h (hy.after hp ht hL) (Or.inr ?_))
    exact (le_add_of_nonneg_right (mul_nonneg hκ.le (dissipation_nonneg P y u 0 (j*L)))).trans
      (hv.trans he)

end Coercive

end HeatRigidity
