module

public import RigidityProof.Dissipation

/-!
## Quantitative converses of the observations (§11)

Each chosen sequence consists of actual global optimizers. Constants are fixed
before the initial state, and the entire ball is available in both converses.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {K μ T : ℝ} {x : H g} {y : Path g} {u : Input g}

theorem power_pos (P : Problem g) : 0 < power P := by unfold power; omega

theorem optimizing_exists (hp : Model P) (x : H g) : ∃ T u y, optimizing P x T u y := by
  choose u y h using fun n : ℕ => hp.optimal_exists (T := (n:ℝ)+1) (by positivity) x
  exact ⟨_,u,y,tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop,
    fun j => ⟨by positivity,(h j).1⟩⟩

theorem exp_to_power {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → a ≤ b + 1 →
      Real.exp (-μ*b) ≤ C / a ^ n := by
  refine ⟨Real.exp μ * (n.factorial : ℝ) / μ ^ n,by positivity,fun a b ha hab => ?_⟩
  have he := Real.pow_div_factorial_le_exp (μ*a) (by positivity) n
  have ht : Real.exp (-μ*b) * Real.exp (μ*a) ≤ Real.exp μ := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hab hμ.le]
  have hi := (mul_le_mul_of_nonneg_left he (Real.exp_pos (-μ*b)).le).trans ht
  rw [mul_pow] at hi
  have hf : 0 < (n.factorial:ℝ) := by positivity
  field_simp at hi ⊢
  linarith only [hi]

theorem window_bound (hy : Heat P T x u y) {l : ℕ} (hl : (l:ℝ)+1 ≤ T)
    (h : ∀ t ∈ Icc (l:ℝ) (l+1), Metric.infDist (y t) (wells P) ≤ K) :
    window P y l ≤ K := by
  have hi := (Metric.continuous_infDist_pt (wells P)).comp_continuousOn
    (hy.2.2.1.mono (Icc_subset_Icc (Nat.cast_nonneg l) hl))
  have he := integral_mono_ae (dt_cont_int hi) (integrable_const K)
    (show ∀ᵐ t ∂dt l (l+1), Metric.infDist (y t) (wells P) ≤ K from
      (dt_ae_closed _ _).mono h)
  simpa only [window, Function.comp_apply, integral_const,dt_univ (le_add_of_nonneg_right zero_le_one),
    add_sub_cancel_left,one_smul] using he

theorem oneWell_twoSided (hp : Model P) (he : OneWell P) : twoSidedObservation P := by
  intro R hR
  obtain ⟨K,μ,hK,hμ,h⟩ := he.exponential R hR.le
  obtain ⟨C,hC,hc⟩ := exp_to_power hμ (power P)
  refine ⟨K*C,initialBall g R,Subset.rfl,subset_closure,fun x hx => ?_⟩
  obtain ⟨T,u,y,hy⟩ := optimizing_exists hp x
  refine ⟨T,u,y,hy,fun j l hl => window_bound (hy.2 j).2.1 hl ?_⟩
  intro t ht
  have hi : t ∈ Icc 0 (T j) := ⟨(Nat.cast_nonneg _).trans ht.1,ht.2.trans hl⟩
  refine (h _ (hy.2 j).1 _ hx _ _ (hy.2 j).2 t hi).trans ?_
  rw [layers,sub_zero,mul_assoc K C,mul_add C,mul_one_div,mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hK.le
  exact add_le_add (hc _ _ (by positivity) (by linarith only [ht.1]))
    (hc _ _ (by linarith only [hl]) (by linarith only [ht.2]))

theorem twoSided_initial (h : twoSidedObservation P) : initialObservation P := by
  intro R hR
  obtain ⟨K,D,hd,hD,h⟩ := h R hR
  refine ⟨K,D,hd,hD,fun x hx => ?_⟩
  obtain ⟨T,u,y,hy,ht⟩ := h x hx
  refine ⟨T,u,y,hy,fun l ε hε => ?_⟩
  have hg : Tendsto (fun j => T j - l) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(l:ℝ)) hy.1
  have hk := ((tendsto_pow_atTop (power_pos P).ne').comp hg).const_div_atTop K
  filter_upwards [hy.1.eventually (eventually_ge_atTop ((l:ℝ)+1)),hk.eventually_lt_const hε]
    with j hj hk
  refine ⟨hj,(ht j l hj).trans ?_⟩
  rw [mul_add,mul_one_div,mul_one_div]
  exact add_le_add le_rfl hk.le

theorem depth_window (hp : Model P) (hy : Heat P T x u y)
    {l : ℕ} (hl : 2 * (l:ℝ) + 1 ≤ T)
    (hb : dissipation P y u l (T-l) ≤ K * (Real.exp (-μ*l) + 1/T))
    (hK : 0 < K) (hT : 0 < T) :
    window P y l ≤ Real.sqrt K * Real.exp (-(μ/2)*l) + Real.sqrt (K/T) := by
  have h₁ : (l:ℝ) + 1 ≤ T - l := by linarith only [hl]
  have h₂ : T - l ≤ T := sub_le_self _ (Nat.cast_nonneg _)
  have hi := (window_sq_le hp hy (h₁.trans h₂)).trans
    ((dissipation_mono hp hy (Nat.cast_nonneg _) le_rfl h₁ h₂).trans hb)
  have hsq : K * (Real.exp (-μ*l) + 1/T) =
      (Real.sqrt K * Real.exp (-(μ/2)*l))^2 + Real.sqrt (K/T)^2 := by
    rw [mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt (div_nonneg hK.le hT.le),sq (Real.exp _),
      ← Real.exp_add,show -(μ/2)*l + -(μ/2)*l = -μ*l by ring,mul_add,mul_one_div]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hsq] at hi
  rw [add_sq]
  linarith only [hi,show 0 ≤ 2 * (Real.sqrt K * Real.exp (-(μ/2)*l)) *
    Real.sqrt (K/T) by positivity]

theorem depth_initial (hp : Model P) (h : depthBound P) : initialObservation P := by
  intro R hR
  obtain ⟨K,μ,hK,hμ,h⟩ := h R hR
  obtain ⟨C,_,hc⟩ := exp_to_power (half_pos hμ) (power P)
  refine ⟨Real.sqrt K*C,initialBall g R,Subset.rfl,subset_closure,fun x hx => ?_⟩
  obtain ⟨T,u,y,hy⟩ := optimizing_exists hp x
  refine ⟨T,u,y,hy,fun l ε hε => ?_⟩
  have hk : Tendsto (fun n => Real.sqrt (K / T n)) atTop (𝓝 0) := by
    simpa using (hy.1.const_div_atTop K).sqrt
  filter_upwards [hy.1.eventually (eventually_ge_atTop (2*(l:ℝ)+1)),hk.eventually_lt_const hε]
    with j hj hk
  have hn := Nat.cast_nonneg (α := ℝ) l
  have hb := h x hx _ (by linarith only [hj,hn]) _ _ (hy.2 j).2 l
    ⟨hn,by linarith only [hj]⟩
  refine ⟨by linarith only [hj,hn],
    (depth_window hp (hy.2 j).2.1 hj hb hK (hy.2 j).1).trans (add_le_add ?_ hk.le)⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hc _ _ (by positivity) (by linarith)) (Real.sqrt_nonneg _)

end HeatRigidity
