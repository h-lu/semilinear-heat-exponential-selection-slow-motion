module

public import RigidityProof.EndMin

/-!
## Proposition 3.2 for both exact prices, at every candidate integer
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {k : ℕ} {A R : ℝ}

theorem exits_defined (hp : Model P) (hk : 8 ≤ k) (hA : 0 ≤ A) :
    (∀ b ∈ wells P, endDefined P k A (Iic 0) b (past P)) ∧
    ContinuousOn (fun b => sInf (endCosts P k A (Iic 0) b (past P))) (wells P) := by
  have hC := amp_nonneg hA k
  have hσ := speed_pos hp hk
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ∃ s T : ℝ, 0 ≤ T ∧ Icc s (s+T) ⊆ Iic 0 ∧
        ∀ (x : wells P) u y, Fits (Iic 0) (steadyInput P x.1) (amplitude k A) (speed P k) u →
          past P u y → |(∫ t in Iic 0, density P u y t) -
            finiteExcess P T x.1 (offset s u)| ≤ ε := by
    let C := amplitude k A
    let r := slowRate g (speed P k)
    have ht := taper_tendsto (slowRate_pos hp.geometry hσ)
    have he := ((ht.div_const r).const_mul (densitySize hp C 0)).add
      ((ht.const_mul (tailSize P C 0)).const_mul (replaySize hp C))
    rw [zero_div,mul_zero,mul_zero,mul_zero,add_zero] at he
    obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (he.eventually_lt_const hε)).exists
    refine ⟨-T,T,hT,by rw [neg_add_cancel]; exact fun _ h => h.2,?_⟩
    exact fun x _ _ hu hy => (exit_truncation hp x.2 hC hσ hu hy hT).trans h.le
  obtain ⟨h₁,h₂⟩ := end_minimum hp hk hA (D := Iic 0) (X := wells P)
    (init := Subtype.val) (b := Subtype.val) continuous_subtype_val continuous_subtype_val
    (fun x => x.2) (E := fun _ => past P) (fun x _ hu => exit_solution hp x.2 hC hσ hu) hcut
  exact ⟨fun b hb => h₁ ⟨b,hb⟩,continuousOn_iff_continuous_domRestrict.mpr h₂⟩

theorem entries_defined (hp : Model P) (hk : 8 ≤ k) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    (∀ x ∈ initialBall g R, ∀ b ∈ wells P, endDefined P k A (Ici 0) b (future P x)) ∧
    ContinuousOn (fun z : H g × H g => sInf (endCosts P k A (Ici 0) z.2 (future P z.1)))
      (initialBall g R ×ˢ wells P) := by
  let S := initialBall g R ×ˢ wells P
  have hC := amp_nonneg hA k
  have hσ := speed_pos hp hk
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ∃ s T : ℝ, 0 ≤ T ∧ Icc s (s+T) ⊆ Ici 0 ∧
        ∀ (z : S) u y, Fits (Ici 0) (steadyInput P z.1.2) (amplitude k A) (speed P k) u →
          future P z.1.1 u y → |(∫ t in Ici 0, density P u y t) -
            finiteExcess P T z.1.1 (offset s u)| ≤ ε := by
    have ht := taper_tendsto (slowRate_pos hp.geometry hσ)
    have he := (ht.div_const (slowRate g (speed P k))).const_mul (densitySize hp (amplitude k A) R)
    rw [zero_div,mul_zero] at he
    obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (he.eventually_lt_const hε)).exists
    refine ⟨0,T,hT,fun _ h => h.1,fun z u y hu hy => ?_⟩
    rw [zero_offset]
    exact (entry_truncation hp z.2.2 z.2.1 hC hσ hR hu hy hT).trans h.le
  obtain ⟨h₁,h₂⟩ := end_minimum hp hk hA (D := Ici 0) (X := S)
    (init := fun z => z.1.1) (b := fun z => z.1.2) continuous_subtype_val.fst
    continuous_subtype_val.snd (fun z => z.2.2) (E := fun z => future P z.1.1)
    (fun z _ hu => entry_solution hp z.2.2 hC hσ hR z.2.1 hu) hcut
  exact ⟨fun x hx b hb => h₁ ⟨(x,b),hx,hb⟩,continuousOn_iff_continuous_domRestrict.mpr h₂⟩

theorem exitAmp_one (hp : Model P) : 1 ≤ (scales P).exitAmp := by
  rw [Bounds.scales_eq]
  exact Bounds.A_one hp

theorem entryAmp_one (hp : Model P) (R : ℝ) : 1 ≤ (scales P).entryAmp R :=
  (exitAmp_one hp).trans (Bounds.entryAmp_ge hp R)

theorem ends_defined (hp : Model P) : endsDefined P := by
  intro k hk
  have h := exits_defined hp hk (zero_le_one.trans (exitAmp_one hp))
  exact ⟨h.1,h.2,fun R hR => entries_defined hp hk (zero_le_one.trans (entryAmp_one hp R)) hR⟩

end HeatRigidity
