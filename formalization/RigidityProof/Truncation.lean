module

public import RigidityProof.EndBound

/-!
## Uniform truncation at both ends (Proposition 3.2)

At the exit the truncated trajectory starts at b. The replay error accounts
for replacing the true past trace by b at the cut.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b : H g} {u v : Input g} {y z : Path g} {s t T C σ R : ℝ}

def flow (P : Problem g) (T : ℝ) (x : H g) (u : Input g) :=
  Classical.epsilon (Heat P T x u)

theorem flow_heat (hp : Model P) (hT : 0 ≤ T) (x : H g) (hu : MemLp u 2 (dt 0 T)) :
    Heat P T x u (flow P T x u) := by
  obtain ⟨y,hy,_⟩ := hp.heat_exists hT x hu
  exact Classical.epsilon_spec ⟨y,hy⟩

def finiteExcess (P : Problem g) (T : ℝ) (x : H g) (u : Input g) :=
  cost P T u (flow P T x u) - m P * T

theorem finiteExcess_eq (hp : Model P) (hy : Heat P T x u y) :
    finiteExcess P T x u = cost P T u y - m P * T := by
  have h := flow_heat hp hy.1 x hy.2.1
  rw [finiteExcess,cost_congr P (v := u) EventuallyEq.rfl (h.unique hy hp EventuallyEq.rfl)]

theorem finiteExcess_congr (hp : Model P) (hT : 0 ≤ T) (x : H g)
    (hu : MemLp u 2 (dt 0 T)) (he : u =ᵐ[dt 0 T] v) :
    finiteExcess P T x u = finiteExcess P T x v := by
  have hy := flow_heat hp hT x hu
  rw [finiteExcess_eq hp (hy.congr (z := flow P T x u) hp.geometry he (fun _ _ => rfl)),finiteExcess,
    cost_congr (z := flow P T x u) P he (fun _ _ => rfl)]

theorem density_integral (hp : Model P) (hy : Heat P T x u y) :
    ∫ t, density P u y t ∂dt 0 T = cost P T u y - m P * T := by
  unfold density cost
  rw [integral_sub (hy.running_integrable hp) (integrable_const _),integral_const,
    dt_univ hy.1,sub_zero,smul_eq_mul,mul_comm T]

theorem density_segment (hp : Model P) (hy : Segment P u y s t) :
    ∫ r, density P u y r ∂dt s t =
      cost P (t-s) (offset s u) (offset s y) - m P * (t-s) := by
  rw [← part_integral (density P u y),← density_integral hp hy]
  rfl

theorem tail_integral_le {D E F : Set ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f D)
    (he : MeasurableSet E) (hs : E ⊆ D) (hsub : D \ E ⊆ F) (hC : 0 ≤ C) (hσ : 0 < σ)
    (h : ∀ᵐ t ∂volume.restrict D, |f t| ≤ C * taper σ t) :
    |(∫ t in D, f t) - ∫ t in E, f t| ≤ C * ∫ t in F, taper σ t := by
  have hl := Measure.restrict_mono (μ := (volume : Measure ℝ)) (ν := volume)
    (show D \ E ⊆ D from sdiff_subset) le_rfl
  have hi := (taper_integrable hσ).const_mul C
  rw [← setIntegral_sdiff he hf hs,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply le_trans (integral_mono_ae (hf.abs.mono_measure hl) hi.integrableOn (ae_mono hl h))
  exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Eventually.of_forall fun _ => mul_nonneg hC (taper_pos _ _).le) hi.integrableOn

theorem taper_future_integral (hσ : 0 < σ) (hT : 0 ≤ T) :
    ∫ t in Ioi T, taper σ t = taper σ T / σ := by
  rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn (taper σ)
    (fun t => Real.exp (-σ*t)) (Ioi T) from fun _ ht => taper_right σ (hT.trans (le_of_lt ht))),
    integral_exp_mul_Ioi (neg_neg_of_pos hσ),neg_div_neg_eq,taper_right σ hT]

theorem taper_past_integral (hσ : 0 < σ) (hT : 0 ≤ T) :
    ∫ t in Iic (-T), taper σ t = taper σ T / σ := by
  rw [setIntegral_congr_fun measurableSet_Iic (show EqOn (taper σ)
    (fun t => Real.exp (σ*t)) (Iic (-T)) from fun _ ht =>
      taper_left σ ((mem_Iic.mp ht).trans (neg_nonpos.mpr hT))),
    integral_exp_mul_Iic hσ,taper_right σ hT,mul_neg,neg_mul]

theorem entry_truncation (hp : Model P) (hb : b ∈ wells P) (hx : x ∈ initialBall g R)
    (hC : 0 ≤ C) (hσ : 0 < σ) (hR : 0 ≤ R) (hu : Fits (Ici 0) (steadyInput P b) C σ u)
    (hy : future P x u y) (hT : 0 ≤ T) :
    |(∫ t in Ici 0, density P u y t) - finiteExcess P T x u| ≤
      densitySize hp C R * (taper (slowRate g σ) T / slowRate g σ) := by
  have ht := future_tail hp hb hx hC hσ hu hy
  have h := density_integrable hp hb hC hσ hR hu ht measurableSet_Ici (future_continuous hy)
  have he : Ici (0:ℝ) \ Icc 0 T ⊆ Ioi T :=
    fun _ hr => lt_of_not_ge fun h => hr.2 ⟨hr.1,h⟩
  have hl := slowRate_pos hp.geometry hσ
  rw [finiteExcess_eq hp (hy T hT),← density_integral hp (hy T hT),← taper_future_integral hl hT]
  exact tail_integral_le h measurableSet_Icc (fun _ h => h.1) he (densitySize_nonneg hp hC hR) hl
    (density_bound hp hb hC hσ hR hu ht measurableSet_Ici)

def replaySize (hp : Model P) (C : ℝ) :=
  P.β / gap g * (tailSize P C 0 + baseNorm P + ‖target hp‖ + tailSize P C 0)

theorem exit_truncation (hp : Model P) (hb : b ∈ wells P) (hC : 0 ≤ C)
    (hσ : 0 < σ) (hu : Fits (Iic 0) (steadyInput P b) C σ u)
    (hy : past P u y) (hT : 0 ≤ T) :
    |(∫ t in Iic 0, density P u y t) - finiteExcess P T b (offset (-T) u)| ≤
      densitySize hp C 0 * (taper (slowRate g σ) T / slowRate g σ) +
      replaySize hp C * (tailSize P C 0 * taper (slowRate g σ) T) := by
  have ht := past_tail hp hb hC hσ hu hy
  have h := density_integrable hp hb hC hσ le_rfl hu ht measurableSet_Iic (past_continuous hp hy)
  have he : Iic (0:ℝ) \ Icc (-T) 0 ⊆ Iic (-T) :=
    fun _ hr => le_of_not_ge fun h => hr.2 ⟨h,hr.1⟩
  have hl := slowRate_pos hp.geometry hσ
  apply le_trans (abs_sub_le _ (∫ t, density P u y t ∂dt (-T) 0) _)
  apply add_le_add
  · rw [← taper_past_integral hl hT]
    exact tail_integral_le h measurableSet_Icc (fun _ h => h.2) he
      (densitySize_nonneg hp hC le_rfl) hl (density_bound hp hb hC hσ le_rfl hu ht measurableSet_Iic)
  have hY := tailSize_nonneg hp hC (le_refl 0)
  have hB := baseNorm_nonneg hp
  have hg := gap_pos hp.geometry
  have hβ := hp.beta_pos
  have ha : StateBound (offset (-T) y) T (tailSize P C 0 + baseNorm P) :=
    fun r hr => ht.state hp hb hC hσ le_rfl (show -T + r ≤ 0 by linarith only [hr.2])
  have hd : dist (y (-T)) b ≤ tailSize P C 0 * taper (slowRate g σ) T := by
    rw [dist_eq_norm]
    simpa only [taper,abs_neg] using ht (-T) (neg_nonpos.mpr hT)
  have hz := flow_heat hp hT b (hy.2 T hT).2.1
  rw [density_segment hp (past_segment hp hy (neg_nonpos.mpr hT) le_rfl),
    zero_sub,neg_neg,finiteExcess,sub_sub_sub_cancel_right]
  refine ((hy.2 T hT).replay hz hp ha
    (hd.trans (mul_le_of_le_one_right hY (taper_le_one hl.le _)))).trans ?_
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end HeatRigidity
