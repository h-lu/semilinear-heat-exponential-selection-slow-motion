module

public import RigidityProof.ControlledPhase

/-!
## A backward comparison on arbitrary controlled paths before a free terminal layer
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

theorem replay_lag (hp : Model P) (hS : 0 ≤ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 0 < a → ∃ d : ℝ, 0 ≤ d ∧
      ∀ {R T : ℝ} {b x : H g} {u : Input g} {y p : Path g},
        BoundedArc P S T x u y → Adjoint P T y p →
        (∀ t ∈ Icc 0 T, BoundedBy (p t) S) → b ∈ wells P → R+d ≤ T →
        (∀ t ∈ Icc 0 (R+d), ‖y t-b‖ ≤ a) → closeOn P b R (C*a) (phase y p) := by
  have hs : S ≤ size P S := le_max_left ..
  obtain ⟨D,hD,he⟩ := hp.adjoint_energy (size P S) (hS.trans hs)
  have hg := gap_pos hp.geometry
  let C := 1+D/gap g
  have hC : 1 ≤ C := le_add_of_nonneg_right (div_nonneg hD hg.le)
  let B := (S+size P S)*‖ones g‖
  have hi := (exp_neg_tendsto hg).mul_const (B^2)
  rw [zero_mul] at hi
  refine ⟨C,hC,fun a ha => ?_⟩
  obtain ⟨d,hd,hd'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hi.eventually_le_const (show 0 < a^2 by positivity))).exists
  refine ⟨d,hd,?_⟩
  intro R T b x u y p hy hp' hpb hb ht h t ht'
  have hr := add_le_add_left ht'.2 d
  have ht₀ := ht'.1
  have hv := le_add_of_nonneg_right (a := t) hd
  have ha' := le_mul_of_one_le_left ha.le hC
  refine max_le ((h _ ⟨ht₀, hv.trans hr⟩).trans ha') ?_
  obtain ⟨_,_,v,l,hv',he'⟩ := hp'
  obtain ⟨z,hz,hh⟩ := (steadyTriple hp hb).2.1
  have h₁ := (hv'.sub (hz.frozen 0 T)).restrict ht₀ (hr.trans ht)
  rw [sub_zero] at h₁
  have h₂ := (triple_adjoint_bound hp (steadyTriple hp hb)).mono
    (show sSup (adjointSizes P) ≤ size P S from (le_max_right ..).trans (le_max_right ..))
  have h₃ := h₁.primitive.reverse_decay hv hp.geometry (M := D*a) (by
    filter_upwards [ae_mono (dt_mono ht₀ (hr.trans ht)) he',h₁.2.2.2,dt_ae_closed t (t+d)]
      with r he'' hl hi'
    exact (he ((hy.states _ (Icc_subset_Icc ht₀ (hr.trans ht) hi')).mono hs)
      (mem_size hp hb S).1 h₂ he'' hh hl).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h _ (Icc_subset_Icc ht₀ hr hi')) hD) (norm_nonneg _)))
  have h₄ : ‖p (t+d)-steadyPrice P b‖ ≤ B := by
    unfold B
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (hpb _ ⟨ht₀.trans hv,hr.trans ht⟩).norm_le h₂.norm_le)
  change ‖-p t-(-steadyPrice P b)‖ ≤ _
  rw [neg_sub_neg,norm_sub_rev]
  apply le_of_sq_le_sq _ (ha.le.trans ha')
  simp only [Pi.sub_apply,add_sub_cancel_left] at h₃
  refine h₃.trans ((add_le_add_left ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h₄ 2) (Real.exp_pos _).le).trans hd') _).trans ?_)
  rw [← div_pow,show C*a = a+D*a/gap g by unfold C; ring,add_sq]
  linarith only [show 0 ≤ 2*a*(D*a/gap g) by positivity]

end Coercive

end HeatRigidity
