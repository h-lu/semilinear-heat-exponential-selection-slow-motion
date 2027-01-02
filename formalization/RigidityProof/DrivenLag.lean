module

public import RigidityProof.Driven

/-!
## Uniform spatial smoothing beyond an arbitrarily short initial layer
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

variable {G F u v p q f r : Path g} {δ μ ε τ : ℝ}

theorem small_lag_before (g : Geometry) (hA : 0 ≤ A) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ d η : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ τ ∧ 0 < η ∧
      nashFactor g * fourth d * (η/d+10*A) ≤ δ := by
  obtain ⟨l,η,hl,hl',hη,he⟩ := lag_small g A hδ
  let d := min l τ
  have hd : 0 < d := lt_min hl hτ
  have hdl : d ≤ l := min_le_left ..
  refine ⟨d,d*(η/l),hd,hdl.trans hl',min_le_right ..,by positivity,?_⟩
  rw [mul_div_cancel_left₀ _ hd.ne']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hdl)) (nashFactor_pos g).le)
      (by positivity : 0 ≤ η/l+10*A)).trans he

theorem smooth_after (hg : Allowed g) (hA : 0 ≤ A) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {R : ℝ} {x : H g} {u f : Path g}, LinearHeat R x f u →
      (∀ᵐ t ∂dt 0 R, ‖f t‖ ≤ A) → (∀ t ∈ Icc 0 R, ‖u t‖ ≤ η) →
      ∀ t ∈ Icc τ R, BoundedBy (u t) δ := by
  obtain ⟨d,η,hd,hd',hdτ,hη,he⟩ := small_lag_before g hA hδ hτ
  refine ⟨η,hη,?_⟩
  intro R x u f hu hf hx t ht
  have hn : 0 ≤ t-d := sub_nonneg.mpr (hdτ.trans ht.1)
  have hl : t-d ≤ t := sub_le_self _ hd.le
  have he' : t-(t-d) = d := by ring
  have hi := (hu.part hn hl ht.2).lag_bound hg (by rwa [he']) (by rwa [he'])
    ((dt_offset_zero (t-d) t).quasiMeasurePreserving.ae (ae_mono (dt_mono hn ht.2) hf)) hA
  rw [offset_end,he'] at hi
  exact hi.mono ((mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right (hx _ ⟨hn,hl.trans ht.2⟩) hd.le) _)
    (mul_nonneg (nashFactor_pos g).le (fourth_nonneg _))).trans he)

def closeOn (P : Problem g) (b : H g) (R d : ℝ) (X : ℝ → E g) :=
  ∀ t ∈ Icc 0 R, ‖X t-label P b‖ ≤ d

theorem driven_lag (hp : Model P) (hS : 0 ≤ S) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {R : ℝ} {X : ℝ → E g} {G : Path g} {b : H g}, 0 < R →
      Driven hp S R X G → b ∈ wells P → closeOn P b R η X →
      ∀ t ∈ Icc τ R, BoundedBy ((X t).1-b) δ := by
  obtain ⟨M,hM,hl⟩ := field_lip hp (size P S)
  obtain ⟨η,hη,he⟩ := smooth_after hp.geometry (add_nonneg hM.le hS) hδ hτ
  refine ⟨min 1 η,lt_min one_pos hη,?_⟩
  intro R X G b hR hx hb hi
  have hu := hx.heat.sub (steady_driven hp hb hS hR).heat
  refine he hu ?_ (fun t ht => (max_le_iff.mp (hi t ht)).1.trans (min_le_right ..))
  filter_upwards [hx.size,dt_ae_closed 0 R] with t ht ht'
  have hn := (hl _ (box_mono (hx.bounded t ht') (le_max_left ..)) _ (mem_size hp hb S)).trans
    (mul_le_of_le_one_right hM.le ((hi t ht').trans (min_le_left ..)))
  simp only [Pi.sub_apply,Pi.zero_apply,add_zero,add_sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add (max_le_iff.mp hn).1 ht)

end Hamilton

end HeatRigidity
