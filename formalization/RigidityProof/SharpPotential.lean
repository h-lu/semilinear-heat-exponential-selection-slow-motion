module

public import RigidityProof.SharpSmoothing

/-!
## Bounds for nonnegative time-dependent potentials with zero initial state
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T M : ℝ} {y v h W : Path g}

theorem forced_zero (hg : Allowed g) (ht : 0 ≤ T) (hw : MemLp W 2 (dt 0 T)) :
    ∃ z p l, LinearHeat T 0 W z ∧ Derivatives 0 T z p l ∧ ∀ᵐ t ∂dt 0 T, p t - l t = W t := by
  obtain ⟨z,p,l,⟨h₀,hz,he⟩,_⟩ := damped_solve hg (le_refl 0) ht hw
  simp only [zero_smul,add_zero] at he
  refine ⟨z,p,l,⟨ht,hw,hz.primitive.continuous ht,h₀,?_⟩,hz,he⟩
  intro s hs _
  refine ⟨p,l,hz.restrict hs.le le_rfl,?_⟩
  filter_upwards [ae_mono (dt_mono hs.le (le_refl T)) he] with _ hr using sub_eq_iff_eq_add'.mp hr

theorem positive_forced (hg : Allowed g) (ht : 0 ≤ T) (hy : Derivatives 0 T y v h)
    (hy₀ : y 0 = 0) (hw : MemLp W 2 (dt 0 T)) (hM : 0 ≤ M)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M)
    (he : ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g, 0 < y r ξ → v r ξ - h r ξ ≤ |W r ξ|) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ Bounds.H₀ g * M := by
  have hl : MemLp (magnitude ∘ W) 2 (dt 0 T) := by
    apply hw.norm.mono' (magnitude_continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    exact Eventually.of_forall fun r => (magnitude_norm (W r)).le
  obtain ⟨z,p,l,hz,hp,hl⟩ := forced_zero hg ht hl
  have hpz := hz.positive hg (Positive.zero _)
    (Eventually.of_forall fun r => magnitude_pos _)
  have hzT := forced_upper hg hz le_rfl
    ((Lp.coeFn_zero ℝ 2 (dx g)).mono fun _ h => h.le)
    (hm.mono fun _ h => (magnitude_norm _).le.trans h) hM
  rw [zero_add] at hzT
  have h₀ : Barrier.energy 0 ((y-z) 0) = 0 := by
    rw [Pi.sub_apply,hy₀,hz.initial,sub_zero,Barrier.energy_zero hg le_rfl]
    exact (Lp.coeFn_zero ℝ 2 (dx g)).mono fun _ h => h.le
  have h₁ := (hy.sub hp).upper ht hg (le_refl 0) (by
    filter_upwards [he,hl,dt_ae_closed 0 T] with r hr h₁ hr'
    have hv := magnitude_ae (W r)
    change p r - l r = magnitude (W r) at h₁
    rw [← h₁] at hv
    filter_upwards [hr,hv,hpz r hr',Lp.coeFn_sub (y r) (z r),Lp.coeFn_sub (v r) (p r),
      Lp.coeFn_sub (h r) (l r),Lp.coeFn_sub (p r) (l r)] with ξ hj hi hk h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply,h₁,h₂,h₃,h₄] at hi ⊢
    intro hn
    linarith only [hi,hj (by linarith only [hk,hn])])
  have h₂ := (Barrier.energy_zero hg le_rfl _).mp
    ((h₁.trans_eq h₀).antisymm (Barrier.energy_nonneg hg le_rfl _))
  filter_upwards [h₂,hzT,Lp.coeFn_sub (y T) (z T)] with ξ hh hi hj
  rw [Pi.sub_apply,hj,Pi.sub_apply,sub_nonpos] at hh
  exact hh.trans hi

theorem potential_bound (hg : Allowed g) (ht : 0 ≤ T) (hy : Derivatives 0 T y v h)
    (hy₀ : y 0 = 0) (hw : MemLp W 2 (dt 0 T)) (hM : 0 ≤ M)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M)
    (he : ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g, ∃ A : ℝ, 0 ≤ A ∧
      v r ξ - h r ξ + A * y r ξ = W r ξ) : BoundedBy (y T) (Bounds.H₀ g * M) := by
  have hi := positive_forced hg ht hy hy₀ hw hM hm (by
    filter_upwards [he] with r hr
    filter_upwards [hr] with ξ hξ
    obtain ⟨A,hA,ha⟩ := hξ
    intro hh
    exact (le_add_of_nonneg_right (mul_nonneg hA hh.le)).trans (ha.le.trans (le_abs_self _)))
  have hl := positive_forced hg ht hy.neg (by simp [hy₀]) hw hM hm (by
    filter_upwards [he] with r hr
    filter_upwards [hr,Lp.coeFn_neg (y r),Lp.coeFn_neg (v r),Lp.coeFn_neg (h r)] with ξ hξ h₁ h₂ h₃
    obtain ⟨A,hA,ha⟩ := hξ
    simp only [Pi.neg_apply,h₁,h₂,h₃]
    intro hh
    linarith only [ha,mul_nonneg hA hh.le,neg_le_abs (W r ξ)])
  filter_upwards [hl,hi,Lp.coeFn_neg (y T)] with ξ h₁ h₂ h₃
  rw [Pi.neg_apply,h₃,Pi.neg_apply] at h₁
  exact abs_le.mpr ⟨neg_le.mp h₁,h₂⟩

end HeatRigidity
