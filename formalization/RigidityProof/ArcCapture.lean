module

public import RigidityProof.ArcTracking

/-!
## Control of the maximum displacement and contraction of the endpoint distance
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

theorem small_capture (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ L K δ : ℝ, 1 ≤ L ∧ 1 ≤ K ∧ 0 < δ ∧
    ∀ {a : ℝ} {b x : H g} {u : Input g} {y : Path g},
      BoundedArc P S L x u y → b ∈ wells P → ‖x-b‖ ≤ δ →
      0 < a → (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ a) →
      (∀ d : ℝ, (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ d) → a ≤ d) →
      HeatSelection.defect P W u y 0 L ≤ δ*a^2 →
      a ≤ K*‖x-b‖ ∧ Metric.infDist (y L) (wells P) ≤ ‖x-b‖/2 := by
  obtain ⟨A,_,hA,he⟩ := ray_exists hp hw hS
  obtain ⟨C,hC,hc⟩ := relative_state hp hw hm h hA
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨L,hL,hl⟩ := well_capture hp hw hm h hA (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨τ,hτ,ht⟩ := prefix_tracking hp hw hm h hS hA L (show (0:ℝ) < 1/(8*C) by positivity)
  obtain ⟨η,hη,hn⟩ := low_defect hp hw hm S (zero_lt_one.trans_le hL) hτ
  let B := S*‖ones g‖ + |stateRadius P| * ‖ones g‖
  let δ := min (min η τ) (η/(1+B^2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδη : δ ≤ η := (min_le_left ..).trans (min_le_left ..)
  have hδτ : δ ≤ τ := (min_le_left ..).trans (min_le_right ..)
  have hδB : δ*(1+B^2) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨L,2*C,δ,hL,by linarith,hδ,?_⟩
  intro a b x u y hy hb hi ha hh hmax hg
  have haB : a ≤ B := hmax _ (fun t h' => (norm_sub_le ..).trans
    (add_le_add (hy.states _ h').norm_le ((well_bound hp hb).mono (le_abs_self _)).norm_le))
  have hg' := hg.trans ((mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha.le haB 2).trans
    (le_add_of_nonneg_left zero_le_one)) hδ.le).trans hδB)
  have haτ := hmax _ (hn hy hb (hi.trans hδη) hg')
  obtain ⟨X,hx,_⟩ := he x hy.initial
  have he' := ht hy hb hx ha haτ hh (hg.trans (mul_le_mul_of_nonneg_right hδτ (sq_nonneg _)))
  have h₁ := hmax (1/(8*C)*a+C*‖x-b‖) fun t ht' =>
    (norm_sub_le_norm_sub_add_norm_sub _ (X t).1 _).trans
      (add_le_add (he' _ ht') (hc hx hb _ ht'.1))
  have h₂ : a ≤ 2*C*‖x-b‖ := by
    have h₃ : (1:ℝ)/(8*C) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ ha.le]
  refine ⟨h₂,(Metric.infDist_le_infDist_add_dist (y := (X L).1)).trans ?_⟩
  have hj := he' L (right_mem_Icc.mpr hy.heat.1)
  rw [← dist_eq_norm] at hj
  refine (add_le_add (hl hx hb L le_rfl) (hj.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))).trans_eq ?_
  field_simp
  ring

end Coercive

end HeatRigidity
