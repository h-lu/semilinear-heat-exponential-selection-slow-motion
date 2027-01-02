module

public import RigidityProof.FixedWindow

/-!
## Section 5.2. Transporting the power estimate through a positive past
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {W : H g → ℝ} {T R S K s : ℝ} {x : H g} {y z : Path g} {u v : Input g}

theorem continue_after (hp : Model P) (hw : ValueLimit P W) (hR : 0 ≤ R)
    (hx : BoundedBy x R) (hy : Calibrated P W T x u y)
    (hs : 0 < s) (ht : s < T) (hz : Calibrated P W (T-s) (y s) v z) :
    EqOn (offset s y) z (Icc 0 (T-s)) := by
  have hj := (hy.restrict hp hw hs.le ht.le).join hp hz
  rw [add_sub_cancel] at hj
  have hi : EqOn y (joinAt s y z) (Ioo s T) :=
    fun _ hr => hy.unique_after hj hp hw hx hR hs hr.1 hr.2 join_left_ae.symm
  have he := Icc_subset_Icc hs.le (le_refl T)
  have hh : EqOn y (joinAt s y z) (Icc s T) :=
    hi.of_subset_closure (hy.state.2.2.1.mono he) (hj.state.2.2.1.mono he)
      Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  intro r hr
  exact (hh (show s+r ∈ Icc s T from offset_range ht.le _ hr)).trans
    (join_right hz.state.2.2.2.1.symm (sub_nonneg.mpr ht.le) hr)

theorem calibrated_power (hp : Model P) (hw : ValueLimit P W) (h : prefixPower P W)
    (hS : 0 ≤ S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T R : ℝ} {x : H g} {u : Input g} {y : Path g},
      0 ≤ R → BoundedBy x R → StateBound y T S → Calibrated P W T x u y →
      ∃ b ∈ wells P, ∀ t ∈ Icc 0 T, ‖y t-b‖ ≤ K/(1+t)^tailPower P := by
  obtain ⟨M,hM,hm⟩ := hw.input_bound hp hS
  obtain ⟨A,hA,ha⟩ := h (|smoothSize g S M|+1) (by positivity)
  let D := S+|stateRadius P| * ‖ones g‖
  have hd : 0 ≤ D := by unfold D; positivity
  let n := tailPower P
  refine ⟨(D+A)*2^n,by positivity,?_⟩
  intro T R x u y hR hx hs hy
  have hh (b : H g) (hb : b ∈ wells P) (t : ℝ) (ht : t ∈ Icc 0 T) (ht' : t ≤ 1) :
      ‖y t-b‖ ≤ (D+A)*2^n/(1+t)^n := by
    have ht₀ := ht.1
    have hi : ‖y t-b‖ ≤ D := (norm_sub_le _ _).trans (add_le_add (hs _ ht)
      ((well_bound hp hb).norm_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))))
    exact (le_div_iff₀ (by positivity)).mpr
      (mul_le_mul (hi.trans (le_add_of_nonneg_right hA.le))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity))
  by_cases ht : 1 < T
  · have hb := hy.state.after_one hp hs (hm hs hy) hM (left_mem_Icc.mpr ht.le)
    obtain ⟨v,z,hz,b,hb',he⟩ := ha _ (hb.mono ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) _ (sub_nonneg.mpr ht.le)
    have hj := continue_after hp hw hR hx hy zero_lt_one ht hz
    refine ⟨b,hb',fun t ht' => ?_⟩
    rcases le_total t 1 with h₁|h₁
    · exact hh b hb' t ht' h₁
    have hu : t-1 ∈ Icc 0 (T-1) := ⟨sub_nonneg.mpr h₁,sub_le_sub_right ht'.2 _⟩
    have hv := he _ hu
    rw [← hj hu,offset_end,add_sub_cancel] at hv
    have hp' := zero_lt_one.trans_le h₁
    exact hv.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      rw [mul_assoc (D+A),← mul_pow]
      exact mul_le_mul (le_add_of_nonneg_left hd)
        (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity) (by positivity)))
  obtain ⟨b,hb⟩ := hp.wells_nonempty
  exact ⟨b,hb,fun t ht' => hh b hb _ ht' (ht'.2.trans (le_of_not_gt ht))⟩

end HeatRigidity
