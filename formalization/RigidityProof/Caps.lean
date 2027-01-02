module

public import RigidityProof.CapFrame
public import RigidityProof.Prices

/-!
## The two comparison domains for optimizers and the mean cost under a comparison
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T R : ℝ} {x b : H g} {y : Path g} {u : Input g}
  {k : ℕ} {φ : H g → ℝ}

open Bounds

theorem capped_from_well (hp : Model P) (ho : Optimal P T x u y) (hx : x ∈ wells P) :
    Capped P u y 0 T := by
  have hr := (well_sizes hp hx).1
  have hs := state_bound_initial hp ho hr (r_nonneg hp)
  have hu := entry_input hp ho hr (r_nonneg hp)
  refine ⟨?_,hu.mono (fun _ h => h.trans (input_cap hp))⟩
  intro t ht
  rcases le_total t 1 with h|h
  · exact early_cap hp ho.1 hx hs hu ht h
  exact after_cap hp ho.1 hs hu ⟨h,ht.2⟩

theorem capped_after_delay (hp : Model P) (ho : Optimal P T x u y)
    (hx : x ∈ initialBall g R) (hT : delay g R ≤ T) : Capped P u y (delay g R) T := by
  obtain ⟨s,hs,hx'⟩ := restart hp ho hx hT
  have hl := hs.2.trans (sub_le_self _ zero_le_one)
  have ht := hl.trans hT
  have hz := ho.tail hp hs.1 ht
  have hi := state_bound hp hz (hx'.trans (le_mul_of_one_le_left (r_nonneg hp)
    (le_max_left _ _)))
  have hh (r' : ℝ) (hr : r' ∈ Icc s T) : ‖y r'‖ ≤ Y P (r P) := by
    simpa only [offset_end] using hi (r'-s) ⟨sub_nonneg.mpr hr.1,sub_le_sub_right hr.2 s⟩
  have hu := optimal_input hp ho hx (initial_nonneg hp.geometry hx) ⟨hs.1,ht⟩ hh
  refine ⟨?_,ae_mono (dt_mono hl le_rfl) (hu.mono fun _ h => h.trans (input_cap hp))⟩
  intro t ht'
  have hw : ∀ᵐ r' ∂dt 0 (T-s), ‖offset s u r'‖ ≤ U₀ P (r P) :=
    (dt_offset_zero s T).quasiMeasurePreserving.ae hu
  have hb := after_cap hp hz.1 hi hw (t := t-s)
    ⟨by linarith only [hs.2,ht'.1],sub_le_sub_right ht'.2 s⟩
  rwa [offset_end] at hb

theorem inCap_bound (hx : inCap P x) : BoundedBy x (scales P).cap := by
  obtain ⟨G,_,h⟩ := hx
  exact h.mono (sub_le_self _ (Real.sqrt_nonneg _))

theorem comparison_mean (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k φ) :
    rho P = m P := by
  obtain ⟨b,hb⟩ := hp.wells_nonempty
  let S := vΩ g * (scales P).cap
  let C := S + ‖b‖
  have hl (T : ℝ) (hT : 0 ≤ T) :
      -(‖steadyPrice P b‖ * C + k * C^2) ≤ excessValue P b T := by
    obtain ⟨u,y,hy,_⟩ := hp.optimal_exists hT b
    have hh := capped_from_well hp hy hb
    have hi := extended_comparison hp hk hc hy.1 le_rfl hT le_rfl hh hb hb
    have ha : 0 ≤ account P k φ u y 0 T b b :=
      (mul_nonneg (by positivity) (dissipation_nonneg ..)).trans hi
    have hyT := state_norm (inCap_bound (hh.1 _ (right_mem_Icc.mpr hT)))
    have hC : ‖y T - b‖ ≤ C := (norm_sub_le _ _).trans (add_le_add_left hyT _)
    have h₁ := (le_abs_self _).trans ((abs_real_inner_le_norm (steadyPrice P b) (y T - b)).trans
      (mul_le_mul_of_nonneg_left hC (norm_nonneg _)))
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC 2)
      (Nat.cast_nonneg k)
    rw [account,show action P u y 0 T = cost P T u y from rfl,hy.cost_eq,
      sub_zero,hy.1.2.2.2.1,charge,charge,sub_self,inner_zero_right,norm_zero] at ha
    unfold excessValue
    linarith only [ha,h₁,h₂]
  obtain ⟨W,hw⟩ := hp.has_correction
  by_contra h
  have he := sub_pos.mpr (hp.rho_le_m.lt_of_ne h)
  have ht := (tendsto_id.atTop_mul_const he).eventually
    (eventually_gt_atTop (W b + 1 + (‖steadyPrice P b‖ * C + k * C^2)))
  obtain ⟨t,ht₀,ht',hw'⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.and
    ((hw.point b).eventually_lt_const (lt_add_one _)))).exists
  change W b + 1 + _ < t * (m P - rho P) at ht'
  have hv := hl t ht₀
  unfold reduced at hw'
  unfold excessValue at hv
  linarith only [ht',hw',hv]

end HeatRigidity
