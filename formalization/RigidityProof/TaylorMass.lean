module

public import RigidityProof.DrivenLag

/-!
## Relative Taylor estimate in time L² from time zero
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

variable {G F u v p q f r : Path g} {δ μ ε τ : ℝ}

def sqPair (z : E g) := pairSq z.1 z.2

theorem sqPair_le {z : E g} (h : ‖z‖ ≤ d) : sqPair z ≤ 2*d^2 := by
  rw [two_mul]
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)

theorem closeOn.mono (h : closeOn P b R d X) (hd : d ≤ a) : closeOn P b R a X :=
  fun t ht => (h t ht).trans hd

theorem taylor_bound (hp : Model P) (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : E g} {b : H g}, X ∈ box g S → b ∈ wells P →
      ‖field hp X-field hp (label P b)-V hp b (X-label P b)‖ ≤ C*‖X-label P b‖ := by
  obtain ⟨M,hM,hl⟩ := field_lip hp (size P S)
  obtain ⟨K,hK⟩ := hp.wells_compact.exists_bound_of_continuousOn (V_cont hp)
  refine ⟨M+|K|,by positivity,?_⟩
  intro X b hx hb
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (hl _ (box_mono hx (le_max_left ..)) _ (mem_size hp hb S))
    (((V hp b).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hK _ hb).trans (le_abs_self _)) (norm_nonneg _))))

theorem taylor_mass (hp : Model P) (hS : 0 ≤ S) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : ℝ → E g} {G : Path g} {b : H g} {d : ℝ},
      Driven hp S R X G → b ∈ wells P → d ≤ δ → closeOn P b R d X →
      (∫ t, sqPair (nonlinear hp b X t) ∂dt 0 R) ≤ ε*d^2 := by
  obtain ⟨C,hC,hc⟩ := taylor_bound hp S
  let τ := min R (ε/(4*C^2))
  have hτ : 0 < τ := lt_min hR (by positivity)
  have ht : τ ≤ R := min_le_left ..
  have hi : τ*(4*C^2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let μ := Real.sqrt (ε/(4*R))
  have hμ : 0 < μ := by unfold μ; positivity
  have hu : μ^2*(4*R) = ε := by
    rw [show μ^2 = ε/(4*R) from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  obtain ⟨σ,hσ,hs⟩ := field_relative hp hS hμ
  obtain ⟨δ,hδ,hd⟩ := driven_lag hp hS hσ hτ
  refine ⟨δ,hδ,?_⟩
  intro X G b d hx hb hh he
  have hl := hd hR hx hb (he.mono hh)
  have hf : Integrable (fun t => sqPair (nonlinear hp b X t)) (dt 0 R) :=
    pair_integrable (dt_memLp (hx.taylor b).fst 2) (dt_memLp (hx.taylor b).snd 2)
  rw [← dt_integral_add hτ.le ht hf]
  have h₁ := integral_mono_ae (hf.mono_measure (dt_mono le_rfl ht))
    (integrable_const (2*(C*d)^2)) ((dt_ae_closed 0 τ).mono fun t ht' => by
      have hh' := Icc_subset_Icc_right ht ht'
      exact sqPair_le ((hc (hx.bounded _ hh') hb).trans
        (mul_le_mul_of_nonneg_left (he _ hh') hC.le)))
  have h₂ := integral_mono_ae (hf.mono_measure (dt_mono hτ.le le_rfl))
    (integrable_const (μ^2*(2*d^2))) ((dt_ae_closed τ R).mono fun t ht' => by
      have hh' : t ∈ Icc 0 R := ⟨hτ.le.trans ht'.1,ht'.2⟩
      have hir : sqPair (nonlinear hp b X t) ≤ μ^2 * sqPair (X t-label P b) :=
        hs (X := X t) hb (hx.bounded t hh') (hl _ ht')
      exact hir.trans (mul_le_mul_of_nonneg_left (sqPair_le (he t hh')) (sq_nonneg μ)))
  rw [integral_const,dt_univ hτ.le,sub_zero,smul_eq_mul] at h₁
  rw [integral_const,dt_univ ht,smul_eq_mul] at h₂
  refine (add_le_add h₁ h₂).trans ?_
  have hv := congrArg (fun z => z*d^2) hu
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg d),
    hv,show 0 ≤ τ*μ^2*d^2 by positivity]

end Hamilton

end HeatRigidity
