module

public import RigidityProof.AllDurations

/-!
## Comparison with two independent affine charges and success for all large indices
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

theorem bounded_inputs (hp : Model P) (hR : 0 ≤ R) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedBy x R → Heat P T x u y → (∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ R) → BoundedArc P S T x u y := by
  refine ⟨max R (stateCap g R (R*‖ones g‖) R),hR.trans (le_max_left ..),?_⟩
  intro T x u y hx hy hu
  exact ⟨hy,fun t ht => (hy.bounded hp hx.norm_le hx hR hu hR t ht).mono (le_max_right ..),
    hu.mono fun _ ht => ht.trans (le_max_left ..)⟩

theorem eventual_comparison (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : prefixPower P W) : ∀ᶠ k : ℕ in atTop, comparison P k W := by
  have hR : 0 ≤ (scales P).cap := zero_le_one.trans (Bounds.cap_one hp)
  obtain ⟨S,hS,he⟩ := bounded_inputs hp hR
  obtain ⟨K,hK,hc⟩ := all_durations hp hw hm h hS
  obtain ⟨C,_,ha⟩ := affine_value hp hw hm (ray_power hp hw h) hS
  filter_upwards [eventually_ge_atTop (8:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*K)),tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1+C))]
    with k hk h₁ h₂
  intro b a p c d q hb hc' x hx T _ u y hy hu
  have h₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h₃ : 2/(k:ℝ) ≤ 1/K := (div_le_div_iff₀ h₀ hK).mpr (by simpa only [one_mul] using h₁)
  have hi := he (inCap_bound hx) hy hu
  have hd := Metric.infDist_le_dist_of_mem (x := x) (triple_well hb)
  rw [dist_eq_norm] at hd
  have hh := mul_le_mul_of_nonneg_left (hc hi) (by positivity : (0:ℝ) ≤ 1/K)
  rw [← mul_assoc,one_div,inv_mul_cancel₀ hK.ne',one_mul,defect_full,excess,hm,hy.2.2.2.1] at hh
  have hl := ha hi.initial (triple_well hb)
  have hr := ha hi.last (triple_well hc')
  rw [steadyPrice_eq hp hb.2.1] at hl
  rw [steadyPrice_eq hp hc'.2.1] at hr
  refine (mul_le_mul_of_nonneg_right h₃ (dissipation_nonneg ..)).trans ?_
  rw [one_div]
  linarith only [hh,pow_le_pow_left₀ Metric.infDist_nonneg hd 2,(abs_le.mp hl).1,
    (abs_le.mp hr).2,mul_le_mul_of_nonneg_right h₂ (add_nonneg
      (sq_nonneg ‖x-b‖) (sq_nonneg ‖y T-c‖)),sq_nonneg ‖y T-c‖]

end Coercive

theorem samples_succeed (hp : Model P) (h : richSamples P) :
    ∃ k φ, succeeds P k φ := by
  obtain ⟨W,hw⟩ := hp.has_correction
  obtain ⟨k,hk,hc⟩ := ((eventually_ge_atTop (8:ℕ)).and
    (Coercive.eventual_comparison hp hw (samples_mean hp h) (samples_prefix hp hw h))).exists
  exact ⟨k,W,value_succeeds hp hw hk hc⟩

theorem initial_succeeds (hp : Model P) (h : initialObservation P) :
    ∃ k φ, succeeds P k φ :=
  samples_succeed hp (initial_samples h)

end HeatRigidity
