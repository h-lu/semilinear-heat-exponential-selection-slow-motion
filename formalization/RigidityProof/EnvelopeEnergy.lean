module

public import RigidityProof.TraceLift

/-!
## Differential inequalities for the exact heat equation via the Moreau energy

Only the energy is regularized. Monotonicity compares its derivative to
the actual nonlinear drift along the given trajectory.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T ε S M : ℝ} {x F W : H g} {y : Path g} {u : Input g}

theorem envelope_drift (hp : Model P) (he : 0 < ε) (hd : Drift P x F) :
    envelope hp he x ≤ ⟪x,F⟫_ℝ := by
  obtain ⟨h,f,hx,hf,rfl⟩ := hd
  exact (envelope_on_domain hp he hx hf).trans (elliptic_energy_le hp hx hf)

theorem envelope_derivative (hp : Model P) (he : 0 < ε) (hd : Drift P x (W-F))
    (hw : ‖W‖ ≤ M) :
    2 * ⟪yosida hp he x,F⟫_ℝ ≤ M^2 := by
  have hi := hd.nonnegative (resolve_graph hp he x) hp
  have hr : x - resolve hp he x = ε • yosida hp he x :=
    sub_eq_iff_eq_add'.mpr (resolve_add hp he x).symm
  rw [hr,real_inner_smul_left] at hi
  have h := nonneg_of_mul_nonneg_right hi he
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at h
  have hs := sq_nonneg ‖yosida hp he x-W‖
  rw [norm_sub_sq_real] at hs
  linarith only [h,hs,pow_le_pow_left₀ (norm_nonneg _) hw 2,sq_nonneg ‖yosida hp he x‖]

theorem envelope_growth (hp : Model P) (he : 0 < ε) (hy : Heat P T x u y)
    (hu : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) :
    2*envelope hp he (y T) ≤ 2*envelope hp he x + T*M^2 := by
  have hc := (envelope_continuous hp he).comp_continuousOn hy.2.2.1
  have h := closed_trace_bound hc (integrable_const (M^2/2)) hy.1 (by
    intro s hs ht
    obtain ⟨v,hv,hm,hd⟩ := (hy.balance hp.geometry hs ht le_rfl).drift
    rw [Function.comp_apply,Function.comp_apply,← hv.envelope_chain ht.le]
    apply integral_mono_ae (dt_inner_integrable (dt_memLp
      ((yosida_lipschitz hp he).continuous.comp_continuousOn (hv.continuous ht.le)) 2)
      hm) (integrable_const _)
    filter_upwards [hd,ae_mono (dt_mono hs.le (le_refl T)) hu] with r hr hm'
    have hw : ‖force hp.geometry u r‖ ≤ M := by
      simpa only [force,Function.comp_apply,LinearIsometry.norm_map]
    exact (le_div_iff₀' two_pos).mpr (envelope_derivative hp he hr hw))
  rw [Function.comp_apply,Function.comp_apply,hy.2.2.2.1,integral_const,
    dt_univ hy.1,sub_zero,smul_eq_mul] at h
  linarith only [h]

theorem envelope_integral (hp : Model P) (he : 0 < ε) (hy : Heat P T x u y)
    (hS : StateBound y T S) (hu : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) :
    2 * (∫ r, envelope hp he (y r) ∂dt 0 T) ≤ ‖x‖^2 + 2*T*S*M := by
  have hc : Integrable (fun r => envelope hp he (y r)) (dt 0 T) :=
    ((envelope_continuous hp he).comp_continuousOn hy.2.2.1).integrableOn_Icc
  have hi := (integrable_const (2*S*M)).sub (hc.const_mul 2)
  have h := closed_trace_bound (hy.2.2.1.norm.pow 2) hi hy.1 (by
    intro s hs ht
    obtain ⟨v,hv,_,hd⟩ := (hy.balance hp.geometry hs ht le_rfl).drift
    apply hv.energy_bound ht.le (hi.mono_measure (dt_mono hs.le le_rfl))
    filter_upwards [hd,ae_mono (dt_mono hs.le (le_refl T)) hu,
      dt_ae_closed s T] with r hr hm hr'
    have hw : ‖force hp.geometry u r‖ ≤ M := by
      simpa only [force,Function.comp_apply,LinearIsometry.norm_map]
    have hl := (le_abs_self _).trans ((abs_real_inner_le_norm (y r) (force hp.geometry u r)).trans
      (mul_le_mul (hS r ⟨hs.le.trans hr'.1,hr'.2⟩) hw (norm_nonneg _) (hS.nonneg hy.1)))
    have hm' := envelope_drift hp he hr
    rw [inner_sub_right] at hm'
    simp only [Pi.sub_apply]
    linarith only [hl,hm'])
  simp only [Pi.sub_apply,Pi.pow_apply,hy.2.2.2.1] at h
  rw [integral_sub (integrable_const _) (hc.const_mul 2),integral_const,integral_const_mul,
    dt_univ hy.1,sub_zero,smul_eq_mul] at h
  linarith only [h,sq_nonneg ‖y T‖]


theorem envelope_unit (hp : Model P) (he : 0 < ε) (hy : Heat P 1 x u y)
    (hS : StateBound y 1 S) (hu : ∀ᵐ r ∂dt 0 1, ‖u r‖ ≤ M) :
    2*envelope hp he (y 1) ≤ (S+M)^2 := by
  have hc : Integrable (fun r => envelope hp he (y r)) (dt 0 1) :=
    ((envelope_continuous hp he).comp_continuousOn hy.2.2.1).integrableOn_Icc
  have hi : (∫ _ : ℝ, 2*envelope hp he (y 1)-M^2 ∂dt 0 1) ≤
      ∫ r, 2*envelope hp he (y r) ∂dt 0 1 := by
    refine integral_mono_ae (integrable_const _) (hc.const_mul 2) ?_
    filter_upwards [dt_ae_closed 0 1] with r hr
    have hh := envelope_growth hp he (hy.part hp.geometry hr.1 hr.2 le_rfl)
      ((dt_offset_zero r 1).quasiMeasurePreserving.ae
        (ae_mono (dt_mono hr.1 (le_refl 1)) hu))
    rw [offset_end] at hh
    linarith only [hh,mul_nonneg hr.1 (sq_nonneg M)]
  rw [integral_const,dt_univ zero_le_one,sub_zero,one_smul,integral_const_mul] at hi
  have hx := hS 0 (left_mem_Icc.mpr zero_le_one)
  rw [hy.2.2.2.1] at hx
  linarith only [hi,envelope_integral hp he hy hS hu,pow_le_pow_left₀ (norm_nonneg _) hx 2]

theorem trace_after_one (hp : Model P) (hy : Heat P T x u y)
    (hS : StateBound y T S) (hM : 0 ≤ M) (hu : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 1 T) :
    ∃ G : Gradient g, ZeroTrace (y t) G ∧ gradientLength G ≤ S+M := by
  apply trace_of_envelope hp (add_nonneg (hS.nonneg hy.1) hM)
  intro ε he
  have ha := sub_nonneg.mpr ht.1
  have hb := sub_le_self t zero_le_one
  have hz := hy.part hp.geometry ha hb ht.2
  have h := hS.part ha hb ht.2
  have hw : ∀ᵐ r ∂dt 0 (t-(t-1)), ‖offset (t-1) u r‖ ≤ M :=
    (dt_offset_zero (t-1) t).quasiMeasurePreserving.ae (ae_mono (dt_mono ha ht.2) hu)
  rw [sub_sub_cancel] at hz h hw
  simpa only [offset,sub_add_cancel] using envelope_unit hp he hz h hw

end HeatRigidity
