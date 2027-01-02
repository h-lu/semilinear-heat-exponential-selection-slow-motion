module

public import RigidityProof.TrackingScales

/-!
## Comparing rays from doubled data on the entire half line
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

theorem tail_oscillation (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ → E g} {x : H g} {s t L : ℝ},
      Ray hp W S x X → 0 < L → L ≤ s → L ≤ t →
      ‖(X t).1-(X s).1‖ ≤ A*(1/L^tailPower P) := by
  obtain ⟨A,hA,ha⟩ := h _ hS
  refine ⟨2*A,by positivity,?_⟩
  intro X x s t L hx hL hs ht
  obtain ⟨b,hb,he⟩ := ha hx
  have hi (r) (hr : L ≤ r) : ‖(X r).1-b‖ ≤ A/L^tailPower P :=
    (show ‖(X r).1-b‖ ≤ ‖X r-label P b‖ from le_max_left ..).trans
      ((he r (hL.le.trans hr)).trans (div_le_div_of_nonneg_left hA.le (by positivity)
        (pow_le_pow_left₀ hL.le (by linarith) _)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    ((add_le_add (hi t ht) ((norm_sub_rev ..).trans_le (hi s hs))).trans_eq (by ring))

theorem discrepancy_change (b : H g) (X Y : ℝ → E g) (t s : ℝ) :
    discrepancy b X Y t - discrepancy b X Y s =
      ((Y t).1-(Y s).1) - (2:ℝ) • ((X t).1-(X s).1) := by
  rw [discrepancy,discrepancy,sub_sub_sub_comm,sub_sub_sub_cancel_right,
    ← smul_sub,sub_sub_sub_cancel_right]

theorem double_estimate (hp : Model P) (hm : rho P = m P) (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {X Y : ℝ → E g} {x y b : H g} {d a : ℝ},
      Ray hp W S x X → Ray hp W S y Y → b ∈ wells P → 0 < d → d ≤ δ → d^trackDegree P = a →
      fits b X a → fits b Y (4*a) → y-b = (2:ℝ) • (x-b) →
      ∀ t : ℝ, 0 ≤ t → ‖discrepancy b X Y t‖ ≤ K*d*a := by
  obtain ⟨A,hA,ha⟩ := double_system (W := W) hp hS
  obtain ⟨L₀,D,hL₀,hD,hd⟩ := Variation.causal hp hm hA.le
  obtain ⟨δ,hδ,_,hδ'⟩ := tracking_scales hp hL₀
  obtain ⟨B,hB,hb'⟩ := tail_oscillation h hS
  refine ⟨δ,Real.sqrt D+3*B,hδ,by positivity,?_⟩
  intro X Y x y b d a hx hy hb h₁ h₂ he hi hj hu t ht
  have h₀ : 0 < a := he ▸ by positivity
  obtain ⟨L,R,hl,hr,hr',hv,hw,hz⟩ := hδ' _ h₁ h₂
  rw [he] at hv hz
  have hL := zero_lt_one.trans_le (hL₀.trans hl)
  obtain ⟨p,hp'⟩ := ha hx hy hb h₀ hi hj hu (by linarith : 0 < R) hv
  have hsmall (r : ℝ) (hs : r ∈ Icc 0 L) :
      ‖discrepancy b X Y r‖ ≤ Real.sqrt D*d*a := by
    have hh := (hd hb hl hr hr' hp').1 _ hs
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h₀).le,mul_div_assoc,hw] at hh
    rw [mul_comm _ a,← inv_mul_le_iff₀ h₀]
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow (Real.sqrt D),Real.sq_sqrt hD.le]
  rcases le_total t L with hs|hs
  · exact (hsmall _ ⟨ht,hs⟩).trans (by linarith only [show 0 ≤ B*d*a by positivity])
  have h₃ := (hb' hx hL le_rfl hs).trans (mul_le_mul_of_nonneg_left hz hB.le)
  have h₄ := (hb' hy hL le_rfl hs).trans (mul_le_mul_of_nonneg_left hz hB.le)
  have hh := norm_sub_le ((Y t).1-(Y L).1) ((2:ℝ) • ((X t).1-(X L).1))
  rw [← discrepancy_change b,norm_smul,Real.norm_of_nonneg zero_le_two] at hh
  exact (norm_le_insert' (discrepancy b X Y t) (discrepancy b X Y L)).trans
    (by linarith only [hh,h₃,h₄,hsmall _ (right_mem_Icc.mpr hL.le)])

end Hamilton

end HeatRigidity
