module

public import RigidityProof.RayTail

/-!
## Smoothing of both components on half lines, allowing rough initial traces
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Axis

namespace Hamilton

variable {W : H g → ℝ} {A B S R L a d K s t : ℝ} {x y b c : H g} {hp : Model P}
  {X Y Z : ℝ → E g}

theorem half_smoothing (hg : Allowed g) (ha : 0 ≤ a)
    (h : Arc 0 (Ici 0) X Z) (hx : ∀ t, 0 ≤ t → ‖X t‖ ≤ a)
    (hz : ∀ t, 0 ≤ t → ‖Z t‖ ≤ a) (ht : 0 ≤ t) :
    BoundedBy (X t).2 (smoothSize g a a) ∧
    (1 ≤ t → PairBound (X t) (smoothSize g a a)) ∧
    (t ≤ 1 → BoundedBy (X 0).1 a → BoundedBy (X t).1 (a+10*a*nashFactor g)) := by
  have hi (r) (hr : 0 ≤ r) : ‖total 0 X Z r‖ ≤ a := by simpa [total] using hz r hr
  refine ⟨?_,fun hh => h.spatial hg (Icc_subset_Ici_self.trans
    (Ici_subset_Ici.mpr (sub_nonneg.mpr hh))) ha
      (fun r hr => hx r ((sub_nonneg.mpr hh).trans hr.1))
      (fun r hr => hi r ((sub_nonneg.mpr hh).trans hr.1)),?_⟩
  · have hb := h.backward hg (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr ht)) (lt_add_one t).le
    rw [add_sub_cancel_left] at hb
    have hv := hb.lag_bound hg one_pos le_rfl (M := a) (by
      filter_upwards [dt_ae_closed 0 1] with r hr
      rw [Pi.neg_apply,norm_neg]
      exact (max_le_iff.mp (hi (t+1-r) (by linarith only [ht,hr.2]))).2) ha
    simp only [backwards,lastPart,add_sub_cancel_right,fourth_one,mul_one,div_one] at hv
    exact hv.mono (mul_le_mul_of_nonneg_left (add_le_add_left
      (max_le_iff.mp (hx _ (ht.trans (lt_add_one _).le))).2 _) (nashFactor_pos g).le)
  intro ht' h₀
  have hb := h.forward hg Icc_subset_Ici_self ht
  rw [sub_zero] at hb
  have hv := hb.short_spatial hg ht' ha h₀ (M := a) (by
    filter_upwards [dt_ae_closed 0 t] with r hr
    simp only [offset,zero_add]
    exact (max_le_iff.mp (hi _ hr.1)).1) ha
  simpa [offset,firstPart] using hv

theorem ray_regular (hp : Model P) (S : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : ℝ → E g} {x b : H g} {a : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 ≤ a → covers b X a →
      ∀ t : ℝ, 0 ≤ t → (1 ≤ t ∨ BoundedBy ((X 0).1-b) a) →
        PairBound (X t-label P b) (K*a) := by
  obtain ⟨M,hM,h⟩ := cover_bounds (W := W) hp S
  have hn := nashFactor_pos g
  have hM' := zero_lt_one.trans_le hM
  refine ⟨M+11*nashFactor g*M,hM.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro X x b a hx hb ha hh t ht he
  have hh' := h hx hb ha hh
  obtain ⟨hp',hi,hj⟩ := half_smoothing hp.geometry (mul_nonneg hM'.le ha) (hx.half hb)
    (fun t ht => (hh' t ht).1) (fun t ht => (hh' t ht).2) ht
  have hu : smoothSize g (M*a) (M*a) ≤ (M+11*nashFactor g*M)*a := by
    unfold smoothSize
    linarith only [mul_nonneg hM'.le ha]
  by_cases ht' : 1 ≤ t
  · exact (hi ht').mono hu
  exact ⟨(hj (le_of_not_ge ht') ((he.resolve_left ht').mono
    (le_mul_of_one_le_left ha hM))).mono (by linarith only [show 0 ≤ M*a*nashFactor g by positivity]),
    hp'.mono hu⟩

end Hamilton

end HeatRigidity
