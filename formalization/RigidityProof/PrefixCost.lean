module

public import RigidityProof.ContinuePrefix

/-!
## Charging the true pair dissipation on a controlled prefix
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

theorem pair_from_gradient (hp : Model P) (hb : b ∈ wells P) (u : U g) {z : E g}
    (hz : ‖z-label P b‖ ≤ a) :
    pairDistSq P z.1 u ≤ 3*a^2 + 2*‖inject hp.geometry
      (u + cut (du_le_dx hp.geometry) (-z.2))‖^2 := by
  let B : H g →L[ℝ] U g := cut (du_le_dx hp.geometry)
  let r := steadyPrice P b
  obtain ⟨hs,ht⟩ := max_le_iff.mp hz
  have hi : ‖B (-z.2-r)‖ ≤ a := (norm_cut_le ..).trans (by
    rw [← norm_neg,neg_sub,show r-(-z.2) = z.2-(-r) by abel]
    exact ht)
  have he : u-steadyInput P b = (u+B (-z.2))-B (-z.2-r) := by
    rw [(steadyTriple hp hb).feedback hp,map_sub]
    unfold r B; abel
  have hh := sub_norm_sq (u+B (-z.2)) (B (-z.2-r))
  refine (pairDistSq_le (steadyInput_mem hb) _ _).trans ?_
  rw [he,LinearIsometry.norm_map]
  change ‖z.1-b‖^2+_ ≤ 3*a^2+2*‖u+B (-z.2)‖^2
  have hs' : ‖z.1-b‖ ≤ a := hs
  linarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hi 2,
    pow_le_pow_left₀ (norm_nonneg _) hs' 2]

theorem Continued.cost (h : Continued hp B L L u y X G) (hy : Heat P L x u y)
    (hb : b ∈ wells P) (hc : closeOn P b L a X) :
    dissipation P y u 0 L ≤ L*(3*a^2)+2*(∫ t, ‖G t‖^2 ∂dt 0 L) := by
  have hi := norm_sq_integrable h.driven.force
  have hj : Integrable (fun _ => 3*a^2) (dt 0 L) := integrable_const _
  refine (integral_mono_ae (dissipation_integrable hp hy) (hj.add (hi.const_mul 2)) ?_).trans_eq ?_
  · filter_upwards [h.gradient,dt_ae_closed 0 L] with t he ht
    rw [Pi.add_apply,he,← h.state ht]
    exact pair_from_gradient hp hb _ (hc _ ht)
  rw [integral_add' hj (hi.const_mul 2),integral_const_mul (2:ℝ),integral_const,
    dt_univ hy.1,sub_zero,smul_eq_mul]

theorem canContinue.cost (hc : canContinue hp W S B K δ) (hd : 0 < δ)
    (hy : BoundedArc P S L x u y) (hb : b ∈ wells P) (ha : 0 ≤ a)
    (h : ∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ a) :
    dissipation P y u 0 L ≤ L*(3*(K*a)^2)+2*(HeatSelection.defect P W u y 0 L/δ) := by
  have hi (d) (hh : a < d) :
      dissipation P y u 0 L ≤ L*(3*(K*d)^2)+2*(HeatSelection.defect P W u y 0 L/δ) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨X,G,hx,he,hg⟩ := hc hy hb le_rfl (ha.trans_lt hh)
      (show 0 < ε*δ/2 by positivity) (fun t ht => (h t ht).trans hh.le)
    have hj := (le_div_iff₀' hd).mpr hg
    apply (hx.cost hy.heat hb he).trans
    rw [add_div,mul_div_right_comm,mul_div_cancel_right₀ _ hd.ne'] at hj
    linarith only [hj]
  have he : Continuous (fun d : ℝ => L*(3*(K*d)^2)+2*(HeatSelection.defect P W u y 0 L/δ)) :=
    by fun_prop
  exact ge_of_tendsto (he.continuousWithinAt (s := Ioi a) (x := a))
    (Eventually.mono self_mem_nhdsWithin hi)

end Coercive

end HeatRigidity
