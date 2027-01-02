module

public import RigidityProof.LayerInput

/-!
## Price bounds for a finite window by extension with the steady input
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {s t R T : ℝ} {x b : H g} {u : Input g} {y : Path g}

theorem extend_window {C σ : ℝ} (hc : 0 ≤ C) (a : U g) (D : Set ℝ)
    (hu : AEStronglyMeasurable u (dt s t))
    (he : ∀ᵐ r ∂dt s t, ‖u r-a‖ ≤ C*taper σ r) :
    ∃ v, Fits D a C σ v ∧ EqOn v u (Icc s t) := by
  let v := fun r => (Icc s t).indicator (fun q => u q-a) r + a
  have hm : AEStronglyMeasurable ((Icc s t).indicator fun q => u q-a) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hu.sub aestronglyMeasurable_const)
  have hv : EqOn v u (Icc s t) := fun _ h => by simp [v,h]
  refine ⟨v,⟨(hm.add aestronglyMeasurable_const).restrict,?_⟩,hv⟩
  apply ae_restrict_of_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he] with r hr
  by_cases h : r ∈ Icc s t
  · rw [hv h]; exact hr h
  simpa [v,h] using mul_nonneg hc (taper_pos σ r).le

def entryConstant (hp : Model P) (k : ℕ) (R : ℝ) :=
  densitySize hp (amplitude k ((scales P).entryAmp R)) R / priceRate P k

theorem entry_error (hp : Model P) (hk : 8 ≤ k) (hx : x ∈ initialBall g R)
    (hb : b ∈ wells P) (hu : enveloped P k ((scales P).entryAmp R) (Ici 0) b u)
    (hy : future P x u y) (ht : 0 ≤ t) :
    |(∫ r in Ici 0, density P u y r) - finiteExcess P t x u| ≤
      entryConstant hp k R * taper (priceRate P k) t := by
  have hc := amp_nonneg (zero_le_one.trans (entryAmp_one hp R)) k
  have h := entry_truncation hp hb hx hc (speed_pos hp hk) (initial_nonneg hp.geometry hx)
    ((enveloped_iff hp hk hb).mp hu) hy ht
  exact h.trans_eq (by unfold entryConstant priceRate; ring)

theorem exit_error (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P)
    (hu : enveloped P k (scales P).exitAmp (Iic 0) b u) (hy : past P u y) (ht : 0 ≤ t) :
    |(∫ r in Iic 0, density P u y r) - finiteExcess P t b (offset (-t) u)| ≤
      exitConstant hp k * taper (priceRate P k) t := by
  have h := exit_truncation hp hb (amp_nonneg (zero_le_one.trans (exitAmp_one hp)) k)
    (speed_pos hp hk) ((enveloped_iff hp hk hb).mp hu) hy ht
  exact h.trans_eq (by unfold exitConstant priceRate; dsimp only; ring)

theorem entry_window (hp : Model P) (hk : 8 ≤ k) (hx : x ∈ initialBall g R)
    (hb : b ∈ wells P) (hy : Heat P t x u y)
    (he : ∀ᵐ r ∂dt 0 t, ‖u r-steadyInput P b‖ ≤
      amplitude k ((scales P).entryAmp R)*taper (speed P k) r) :
    entryPrice P k R x b ≤ cost P t u y - m P*t + entryConstant hp k R * taper (priceRate P k) t := by
  obtain ⟨v,hv,hq⟩ := extend_window (amp_nonneg (zero_le_one.trans (entryAmp_one hp R)) k)
    _ (Ici 0) hy.2.1.aestronglyMeasurable he
  have hu := (enveloped_iff hp hk hb).mpr hv
  have hh := ((ends_defined hp k hk).2.2 R (initial_nonneg hp.geometry hx)).1 x hx b hb
  obtain ⟨z,hz,_,hi⟩ := hh.1 _ hu
  refine (hh.2.2 (show (∫ r in Ici 0, density P v z r) ∈ entries P k R x b from
    ⟨v,z,hu,hz,hi,rfl⟩)).trans ?_
  have h := (abs_le.mp (entry_error hp hk hx hb hu hz hy.1)).2
  rw [← finiteExcess_eq hp hy,finiteExcess_congr hp hy.1 x hy.2.1
    ((dt_ae_closed 0 t).mono (fun _ h => (hq h).symm))]
  exact sub_le_iff_le_add'.mp h

theorem exit_window (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) (ht : 0 ≤ t)
    (hu : MemLp u 2 (dt (-t) 0))
    (he : ∀ᵐ r ∂dt (-t) 0, ‖u r-steadyInput P b‖ ≤
      amplitude k (scales P).exitAmp*taper (speed P k) r) :
    exitPrice P k b ≤ finiteExcess P t b (offset (-t) u) +
      exitConstant hp k * taper (priceRate P k) t := by
  obtain ⟨v,hv,hq⟩ := extend_window (amp_nonneg (zero_le_one.trans (exitAmp_one hp)) k)
    _ (Iic 0) hu.aestronglyMeasurable he
  have hw := (enveloped_iff hp hk hb).mpr hv
  have hh := (ends_defined hp k hk).1 b hb
  obtain ⟨z,hz,_,hi⟩ := hh.1 _ hw
  refine (hh.2.2 (show (∫ r in Iic 0, density P v z r) ∈ exits P k b from
    ⟨v,z,hw,hz,hi,rfl⟩)).trans ?_
  have h := (abs_le.mp (exit_error hp hk hb hw hz ht)).2
  have hs : offset (-t) v =ᵐ[dt 0 t] offset (-t) u := by
    filter_upwards [dt_ae_closed 0 t] with r hr
    exact hq (show -t+r ∈ Icc (-t) 0 by constructor <;> linarith only [hr.1,hr.2])
  rw [finiteExcess_congr hp ht b (hz.2 t ht).2.1 hs] at h
  exact sub_le_iff_le_add'.mp h

end HeatRigidity
