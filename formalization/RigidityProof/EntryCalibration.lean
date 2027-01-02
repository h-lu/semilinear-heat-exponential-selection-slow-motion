module

public import RigidityProof.Prices

/-!
## Equality cases in the entrance problem and the steady singleton (§10)
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {k : ℕ} {φ W : H g → ℝ} {R T A : ℝ} {x b c : H g}
  {u : Input g} {y : Path g}

theorem future_converges (hp : Model P) (hk : 8 ≤ k) (hA : 0 ≤ A)
    (hb : b ∈ wells P) (hx : x ∈ initialBall g R) (hu : enveloped P k A (Ici 0) b u)
    (hy : future P x u y) : Tendsto y atTop (𝓝 b) := by
  have h := future_tail hp hb hx (amp_nonneg hA k) (speed_pos hp hk)
    ((enveloped_iff hp hk hb).mp hu) hy
  have ht := (taper_tendsto (priceRate_pos hp hk)).const_mul (tailSize P (amplitude k A) R)
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono h) ht

theorem future_cost (hp : Model P) (hm : rho P = m P) (hk : 8 ≤ k) (hA : 0 ≤ A)
    (hb : b ∈ wells P) (hx : x ∈ initialBall g R) (hu : enveloped P k A (Ici 0) b u)
    (hy : future P x u y) :
    Tendsto (fun T => excess P T u y) atTop (𝓝 (∫ t in Ici 0, density P u y t)) := by
  have ht := ((taper_tendsto (priceRate_pos hp hk)).div_const (priceRate P k)).const_mul
    (densitySize hp (amplitude k A) R)
  rw [zero_div,mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have h := entry_truncation hp hb hx (amp_nonneg hA k) (speed_pos hp hk)
    (initial_nonneg hp.geometry hx) ((enveloped_iff hp hk hb).mp hu) hy hT
  rw [finiteExcess_eq hp (hy T hT),abs_sub_comm] at h
  rw [Real.norm_eq_abs,excess,hm]
  exact h

theorem entry_budget (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hA : 0 ≤ A) (hb : b ∈ wells P) (hx : x ∈ initialBall g R)
    (hu : enveloped P k A (Ici 0) b u) (hy : future P x u y) :
    W x ≤ (∫ t in Ici 0, density P u y t) + W b ∧
    ((∫ t in Ici 0, density P u y t) + W b ≤ W x →
      ∀ T : ℝ, 0 ≤ T → Calibrated P W T x u y) := by
  have ht := (future_cost hp hm hk hA hb hx hu hy).add
    (((hw.continuous hp).tendsto b).comp (future_converges hp hk hA hb hx hu hy))
  constructor
  · exact ge_of_tendsto ht ((eventually_ge_atTop (0:ℝ)).mono
      fun T hT => hw.domination hp (hy T hT))
  intro he T hT
  refine (Calibrated.iff_defect (hy T hT)).mpr (le_antisymm ?_
    ((hy T hT).defect_nonneg hp hw le_rfl hT le_rfl))
  apply le_trans _ (sub_nonpos.mpr he)
  apply ge_of_tendsto (ht.sub_const (W x))
  filter_upwards [eventually_ge_atTop T] with t ht'
  have hl := (hy t (hT.trans ht')).defect_le hp hw le_rfl hT ht' le_rfl
  rw [defect_full P W u y t,(hy T hT).2.2.2.1] at hl
  exact hl

theorem value_le_score (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (he : EqOn φ W (wells P)) (hx : x ∈ initialBall g R) (hb : b ∈ wells P) :
    W x ≤ score P k φ R x b := by
  obtain ⟨u,y,hu,hy,_,hi⟩ := (entry_least hp hk (initial_nonneg hp.geometry hx) hx hb).1
  rw [score,hi,he hb]
  exact (entry_budget hp hm hw hk (zero_le_one.trans (entryAmp_one hp R)) hb hx hu hy).1

theorem value_le_correction (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (he : EqOn φ W (wells P)) (hx : x ∈ initialBall g R) :
    W x ≤ correction P k φ R x := by
  apply le_csInf (hp.wells_nonempty.image _)
  rintro _ ⟨b,hb,rfl⟩
  exact value_le_score hp hm hw hk he hx hb

theorem cost_at_well (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hs : succeeds P k φ) (he : EqOn φ W (wells P)) (hb : b ∈ wells P)
    (hr : BoundedBy b R) : correction P k φ R b = W b ∧ b ∈ entranceLabels P k φ R b := by
  have hi := (hs.correct_least hp (initial_nonneg hp.geometry hr) hr).2 ⟨b,hb,rfl⟩
  have h : score P k φ R b b ≤ W b := by
    rw [score,he hb]
    exact add_le_of_nonpos_left (entry_nonpos hp hs.1 hb hr)
  have hl := value_le_correction hp hm hw hs.1 he (R := R) hr
  exact ⟨(hi.trans h).antisymm hl,hb,(h.trans hl).antisymm hi⟩

theorem steady_entrance (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hs : succeeds P k φ) (he : EqOn φ W (wells P)) (hb : b ∈ wells P)
    (hr : BoundedBy b R) : entranceLabels P k φ R b = {b} := by
  have hR := initial_nonneg hp.geometry hr
  obtain ⟨hl,hb'⟩ := cost_at_well hp hm hw hs he hb hr
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hb',?_⟩
  rintro c ⟨hc,hc'⟩
  obtain ⟨u,y,hu,hy,_,hi⟩ := (entry_least hp hs.1 hR hr hc).1
  rw [score,hi,he hc,hl] at hc'
  have hA := zero_le_one.trans (entryAmp_one hp R)
  have hd := (entry_budget hp hm hw hs.1 hA hc (R := R) hr hu hy).2 hc'.le
  have hf : y =ᶠ[atTop] fun _ => b := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hd (t+1) (by linarith)).fixed hp hw hm hb hr hR ht (by linarith)
  exact tendsto_nhds_unique (future_converges hp hs.1 hA hc (R := R) hr hu hy)
    (tendsto_const_nhds.congr' hf.symm)

end HeatRigidity
