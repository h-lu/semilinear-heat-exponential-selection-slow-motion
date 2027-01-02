module

public import RigidityProof.Ascoli

/-!
## Rescaled paths, extended at both ends by their interior traces
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {T R a s t : ℝ} {x : H g} {y : Path g} {u : Input g}

def clipTime (P : Problem g) (k : ℕ) (R a T t : ℝ) :=
  max (coreLeft P k R a T) (min (coreRight P k a T) (T*t))

def clipped (P : Problem g) (k : ℕ) (R a T : ℝ) (y : Path g) := y ∘ clipTime P k R a T

theorem Core.clip_mem (l : Core P k R a T x u y) (t : ℝ) :
    clipTime P k R a T t ∈ coreSet P k R a T :=
  ⟨le_max_left _ _,max_le l.ends (min_le_left _ _)⟩

theorem Core.clip_cont (l : Core P k R a T x u y) :
    Continuous (clipped P k R a T y) :=
  l.layer.opt.1.2.2.1.comp_continuous (by unfold clipTime; fun_prop)
    (fun t => l.subset (l.clip_mem t))

theorem Core.clip_zero (l : Core P k R a T x u y) :
    clipped P k R a T y 0 = y (coreLeft P k R a T) := by
  have hi : 0 ≤ coreLeft P k R a T := (l.subset (left_mem_Icc.mpr l.ends)).1
  rw [clipped,Function.comp_apply,clipTime,mul_zero,max_eq_left ((min_le_right _ _).trans hi)]

theorem Core.clip_one (l : Core P k R a T x u y) :
    clipped P k R a T y 1 = y (coreRight P k a T) := by
  have hi : coreRight P k a T ≤ T := (l.subset (right_mem_Icc.mpr l.ends)).2
  rw [clipped,Function.comp_apply,clipTime,mul_one,min_eq_left hi,max_eq_right l.ends]

theorem clip_dist (P : Problem g) (k : ℕ) (R a : ℝ) (hT : 0 < T) (hst : s ≤ t) :
    clipTime P k R a T s ≤ clipTime P k R a T t ∧
    (clipTime P k R a T t-clipTime P k R a T s)/T ≤ dist s t := by
  have hh := mul_le_mul_of_nonneg_left hst hT.le
  have hm : clipTime P k R a T s ≤ clipTime P k R a T t :=
    max_le_max le_rfl (min_le_min le_rfl hh)
  refine ⟨hm,(div_le_iff₀' hT).mpr ?_⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),mul_sub]
  let f := fun r => max (coreLeft P k R a T) (min (coreRight P k a T) r)
  have hl : LipschitzWith 1 f :=
    (LipschitzWith.id.const_min _).const_max _
  have hi := hl.dist_le_mul (T*t) (T*s)
  change f (T*s) ≤ f (T*t) at hm
  rwa [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hm),
    abs_of_nonneg (sub_nonneg.mpr hh),NNReal.coe_one,one_mul] at hi

def coreModulus (P : Problem g) (a z : ℝ) := 4*Cs P*Real.sqrt (6*a*z)

theorem coreModulus_mono (hp : Model P) (ha : 0 < a) : Monotone (coreModulus P a) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left h (by positivity))) (mul_nonneg (by norm_num) (Cs_pos hp).le)

theorem Core.clip_osc (l : Core P k R a T x u y) (hp : Model P) (hk : 8 ≤ k) (s t : ℝ) :
    dist (clipped P k R a T y s) (clipped P k R a T y t) ≤
      (1+Cs P)*coreError P k a T + coreModulus P a (dist s t+1/T) := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s]
    exact this _ _ (le_of_not_ge hst)
  obtain ⟨h,h'⟩ := clip_dist P k R a l.time_pos hst
  exact (l.osc hp hk (l.clip_mem s) (l.clip_mem t) h).trans
    (add_le_add le_rfl (coreModulus_mono hp l.scale (add_le_add h' le_rfl)))

theorem clipped_eq (P : Problem g) (k : ℕ) (R a : ℝ) (hs : 0 < s) (ht : t < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ y, EqOn (clipped P k R a T y) (fun z => y (T*z)) (Icc s t) := by
  filter_upwards [width_small P k a (delay g R) hs,width_small P k a 0 (sub_pos.mpr ht),
    eventually_ge_atTop (0:ℝ)] with T hl hr hT
  intro y z hz
  have h₁ : coreLeft P k R a T ≤ T*z := hl.trans (mul_le_mul_of_nonneg_left hz.1 hT)
  have h₂ : T*z ≤ coreRight P k a T :=
    (mul_le_mul_of_nonneg_left hz.2 hT).trans (by unfold coreRight; linarith only [hr])
  rw [clipped,Function.comp_apply,clipTime,min_eq_right h₂,max_eq_right h₁]

end HeatRigidity
