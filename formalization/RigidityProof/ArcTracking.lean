module

public import RigidityProof.LowDefect

/-!
## Tracking a calibrated ray from exactly the same initial datum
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

theorem prefix_tracking (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) (hA : 0 ≤ A) (L : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {a : ℝ} {b x : H g} {u : Input g} {y : Path g} {X : ℝ → E g},
      BoundedArc P S L x u y → b ∈ wells P → Ray hp W A x X → 0 < a → a ≤ τ →
      (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ a) → HeatSelection.defect P W u y 0 L ≤ τ*a^2 →
      ∀ t ∈ Icc 0 L, ‖y t-(X t).1‖ ≤ ε*a := by
  obtain ⟨B,K,δ,hB,hK,hδ,hc⟩ := continue_prefix hp hw hm h hS
  obtain ⟨C,hC,he⟩ := phase_relative hp hw hm h hA
  let M := max K C
  have hM : 1 ≤ M := hK.trans (le_max_left ..)
  have hM' := zero_lt_one.trans_le hM
  have hs : 0 ≤ max B A := hB.trans (le_max_left ..)
  obtain ⟨R,η,hl,hr,hη,hv⟩ := driven_window hp hm hs L (div_pos hε hM')
  let τ := min (η/M) (δ*η/2)
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨τ,hτ,?_⟩
  intro a b x u y X hy hb hx ha hi hh hj
  obtain ⟨Y,G,hg,hu,hg'⟩ := hc hy hb hl ha (mul_pos hτ (sq_pos_of_pos ha)) hh
  have ht₀ := hy.heat.1
  have hx' : ‖x-b‖ ≤ a := by
    rw [← hy.heat.2.2.2.1]
    exact hh _ (left_mem_Icc.mpr ht₀)
  have hy' : (Y 0).1 = x := (hg.state (left_mem_Icc.mpr ht₀)).trans hy.heat.2.2.2.1
  have hi' : closeOn P b R (M*a) X := fun t ht =>
    (he hx hb _ ht.1).trans (mul_le_mul (le_max_right ..) hx' (norm_nonneg _) hM'.le)
  have hj' : (∫ t, ‖G t‖^2 ∂dt 0 R) ≤ η*(M*a)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le
      (le_mul_of_one_le_left ha.le hM) 2) hη.le)
    apply (mul_le_mul_iff_right₀ hδ).mp
    have hl' : τ ≤ δ*η/2 := min_le_right ..
    linarith only [hg',hj,mul_le_mul_of_nonneg_right hl' (sq_nonneg a)]
  have h₁ := hv (hg.driven.enlarge (le_max_left ..))
    ((hx.driven hA (zero_lt_one.trans_le hr)).enlarge (le_max_right ..)) hb (mul_pos hM' ha)
    ((le_div_iff₀' hM').mp (hi.trans (min_le_left ..)))
    (hu.mono (mul_le_mul_of_nonneg_right (le_max_left ..) ha.le)) hi'
    (by rw [hy',hx.initial,sub_self,norm_zero];positivity) hj'
  intro t ht
  rw [← hg.state ht]
  exact (h₁ _ ht).trans_eq (by field_simp)

end Coercive

end HeatRigidity
