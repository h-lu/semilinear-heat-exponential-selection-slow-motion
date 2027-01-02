module

public import RigidityProof.OptimalExtension

/-!
## Extending a bounded controlled path with an arbitrarily accurate gradient bound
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

structure Continued (hp : Model P) (S L R : ℝ) (u : Input g) (y : Path g)
    (X : ℝ → E g) (G : Path g) : Prop where
  driven : Driven hp S R X G
  state : EqOn (firstPart X) y (Icc 0 L)
  gradient : ∀ᵐ t ∂dt 0 L,
    G t = inject hp.geometry (u t + cut (du_le_dx hp.geometry) (-(X t).2))

def canContinue (hp : Model P) (W : H g → ℝ) (S B K δ : ℝ) :=
  ∀ {L R a η : ℝ} {b x : H g} {u : Input g} {y : Path g},
    BoundedArc P S L x u y → b ∈ wells P → L ≤ R → 0 < a → 0 < η →
    (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ a) →
    ∃ X G, Continued hp B L R u y X G ∧ closeOn P b R (K*a) X ∧
      δ*(∫ t, ‖G t‖^2 ∂dt 0 R) ≤ HeatSelection.defect P W u y 0 L + η

theorem continue_prefix (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ B K δ : ℝ, 0 ≤ B ∧ 1 ≤ K ∧ 0 < δ ∧ canContinue hp W S B K δ := by
  obtain ⟨B,K,hB,hK,he⟩ := extend_state hp hw hm h hS
  obtain ⟨A,_,δ,_,hδ,hr⟩ := hp.replays hB hB
  let M := max B A
  have hb : B ≤ M := le_max_left ..
  have ha : A ≤ M := le_max_right ..
  have hm' : 0 ≤ M := hB.trans hb
  obtain ⟨C,hC,hl⟩ := replay_lag hp hm'
  refine ⟨M+M*‖ones g‖,C*K,δ,by positivity,one_le_mul_of_one_le_of_one_le hC hK,hδ,?_⟩
  intro L R a η b x u y hy hw' hL hi hη hy'
  obtain ⟨d,hd,hh⟩ := hl (K*a) (mul_pos (zero_lt_one.trans_le hK) hi)
  obtain ⟨T,v,z,ht,hz,hs,hv,hu,hg⟩ := he hy hw' (hL.trans (le_add_of_nonneg_right hd)) hi hη hy'
  obtain ⟨p,hp'⟩ := hr hz.initial hz.heat hz.controls
  obtain ⟨q,j,hq⟩ := hp'.backward
  have hj := hq.adjoint hz.heat.1
  have hj' (t) (ht : t ∈ Icc 0 T) := (hp'.bounded t ht).mono ha
  have h₁ := hy.heat.1.trans hL
  have h₂ := (le_add_of_nonneg_right hd).trans ht
  refine ⟨phase z p,perturbation hp v p,
    ⟨(hz.mono hb).driven_on hp hj hj' hm' h₁ h₂,hs,?_⟩,?_,?_⟩
  · filter_upwards [hv] with t hv'
    simp only [perturbation,HeatSelection.force,controlGradient,phase,neg_neg,hv']
  · rw [mul_assoc]
    exact hh (hz.mono hb) hj hj' hw' ht hu
  simp only [perturbation_norm]
  have hf := norm_sq_integrable (gradient_mem hp.geometry hz.heat.2.1 hj.1)
  exact (mul_le_mul_of_nonneg_left (integral_mono_measure (dt_mono le_rfl h₂)
    (Eventually.of_forall fun _ => sq_nonneg _) hf) hδ.le).trans (hp'.control.trans hg)

end Coercive

end HeatRigidity
