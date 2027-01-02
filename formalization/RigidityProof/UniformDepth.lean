module

public import RigidityProof.ValueUpper

/-!
## Uniform depth estimates including the initial delay
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {φ W : H g → ℝ} {R T s t h μ A : ℝ}
  {x : H g} {u : Input g} {y : Path g}

theorem linear_dissipation (hp : Model P) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T x u y}, x ∈ initialBall g R → Optimal P T x u y →
      ∀ t ∈ Icc 0 T, dissipation P y u 0 t ≤ C*t := by
  obtain ⟨S,hS,_,hs⟩ := hp.bounded_states (R*‖ones g‖) 0
  obtain ⟨M,hM,hm⟩ := hp.optimal_input_bound (R*‖ones g‖)
  obtain ⟨⟨b,a⟩,hb⟩ := hp.optima_nonempty
  let C := (S+‖b‖)^2 + (M+‖a‖)^2
  refine ⟨C,by unfold C; positivity,fun {T x u y} hx ho t ht => ?_⟩
  have hi := BoundedBy.norm_le hx
  have hy := hs hi ho.1 (by rw [ho.cost_eq,sub_self])
  have hu := hm hi ho
  rw [show C*t = ∫ _ : ℝ, C ∂dt 0 t by rw [integral_const,dt_univ ht.1,sub_zero,smul_eq_mul,mul_comm]]
  apply integral_mono_ae ((dissipation_integrable hp ho.1).mono_measure (dt_mono le_rfl ht.2))
    (integrable_const _)
  filter_upwards [ae_mono (dt_mono le_rfl ht.2) hu,dt_ae_closed 0 t] with r hr hr'
  exact (pairDistSq_le hb _ _).trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ b).trans
      (add_le_add (hy _ ⟨hr'.1,hr'.2.trans ht.2⟩) le_rfl)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ a).trans
      (add_le_add hr le_rfl)) 2))

theorem delayed_depth (hp : Model P) (hw : ValueLimit P W) (hk : 8 ≤ k)
    (hc : comparison P k W) (R : ℝ) (hμ : 0 < μ) (hle : μ ≤ depthRate P k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T x u y}, x ∈ initialBall g R → Optimal P T x u y →
      ∀ h ∈ Icc 0 (T/2), ∀ E : ℝ, 0 ≤ E → (8 ≤ T → (k:ℝ)*(excessValue P x T-W x) ≤ E) →
      dissipation P y u h (T-h) ≤ E+C*Real.exp (-μ*h) := by
  obtain ⟨B,hB,hb⟩ := linear_dissipation hp R
  let d := delay g R
  let L := d+8
  let C := B*L+2*mass P k
  have hd : 0 ≤ d := delay_nonneg g R
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < mass P k := zero_lt_one.trans_le (mass_one hp hk)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C*Real.exp (μ*L),by positivity,fun {T x u y} hx ho h hh E hE he => ?_⟩
  rw [mul_assoc,← Real.exp_add,show μ*L + -μ*h = μ*(L-h) by ring]
  have ht : 0 ≤ T := ho.1.1
  have hh' := hh.1
  have hf : h ≤ T/2 := hh.2
  have hj : B*L ≤ C := le_add_of_nonneg_right (by positivity)
  have h' : 2*mass P k ≤ C := le_add_of_nonneg_left (by positivity)
  by_cases hs : T ≤ L
  · have h₁ : 1 ≤ Real.exp (μ*(L-h)) := Real.one_le_exp_iff.mpr
      (mul_nonneg hμ.le (by linarith))
    exact (dissipation_mono hp ho.1 le_rfl hh' (sub_le_self _ hh') le_rfl).trans
      ((hb hx ho T (right_mem_Icc.mpr ht)).trans
        (((mul_le_mul_of_nonneg_left hs hB).trans hj).trans
          ((le_mul_of_one_le_right hC.le h₁).trans (le_add_of_nonneg_left hE))))
  have hd' : d ≤ T := by unfold L at hs; linarith
  have hG := he (by unfold L at hs; linarith)
  have hy {h : ℝ} := middle_depth (h := h) hp (comparison_mean hp hk hc) hw hk hc ho hx
  rcases le_total h d with h₁ | h₁
  · have h₂ := hy (h := 0) ⟨le_rfl,by change 0 ≤ (T-d)/2; linarith⟩
    rw [add_zero,sub_zero,mul_zero,neg_zero,Real.exp_zero,mul_one] at h₂
    refine (dissipation_mono hp ho.1 le_rfl hh' (sub_le_self _ hh') le_rfl).trans ?_
    rw [← dissipation_add hp ho.1 le_rfl hd hd' le_rfl]
    have h₃ := le_mul_of_one_le_right hC.le (Real.one_le_exp_iff.mpr
      (mul_nonneg hμ.le (by unfold L; linarith : 0 ≤ L-h)))
    refine le_trans ?_ (add_le_add le_rfl h₃)
    unfold C L
    linarith only [h₂,hG,hb hx ho d ⟨hd,hd'⟩,hB]
  have h₂ := hy (h := h-d) ⟨sub_nonneg.mpr h₁,by change h-d ≤ (T-d)/2; linarith⟩
  change dissipation P y u (d+(h-d)) _ ≤ _ at h₂
  rw [add_sub_cancel] at h₂
  refine (dissipation_mono hp ho.1 hh' le_rfl (show T-h ≤ T-(h-d) by linarith)
    (sub_le_self _ (sub_nonneg.mpr h₁))).trans (h₂.trans (add_le_add hG ?_))
  refine mul_le_mul h' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC.le
  unfold L
  linarith only [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr h₁),hμ]


theorem succeeds.depth (hs : succeeds P k φ) (hp : Model P) : depthBound P := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hc := comparison_congr (hs.eq_value hp hw) hs.2.2.1
  have hμ := depthRate_pos hp hs.1
  intro R hR
  obtain ⟨B,hB,hb⟩ := hs.upper hp hw hR.le
  obtain ⟨C,hC,hd⟩ := delayed_depth hp hw hs.1 hc R hμ le_rfl
  have hk := positive_index hs.1
  refine ⟨k*B+C,_,by positivity,hμ,?_⟩
  intro x hx T ht u y ho h hh
  have hT : 0 < T := by linarith
  have hE : 0 ≤ k*(B/T) := by positivity
  refine (hd hx ho h hh _ hE (fun h₈ =>
    mul_le_mul_of_nonneg_left (hb T h₈ x hx) hk.le)).trans ?_
  have hv := div_pos hC hT
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [mul_pos (mul_pos hk hB) (Real.exp_pos (-depthRate P k*h)),hv]

def matched (P : Problem g) (k : ℕ) (φ : H g → ℝ) (R : ℝ) (x : H g) : Prop :=
  (entranceLabels P k φ R x ∩ exitLabels P k φ).Nonempty

theorem succeeds.match_depth (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R) :
    ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ ∀ {T x u y}, x ∈ initialBall g R → matched P k φ R x →
      Optimal P T x u y → ∀ h ∈ Icc 0 (T/2),
      dissipation P y u h (T-h) ≤ K*Real.exp (-μ*h) := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hc := comparison_congr (hs.eq_value hp hw) hs.2.2.1
  obtain ⟨B,hB,hb⟩ := hs.match_upper hp hw hR
  let μ := min (depthRate P k) (priceRate P k/2)
  have hμ : 0 < μ := lt_min (depthRate_pos hp hs.1) (half_pos (priceRate_pos hp hs.1))
  obtain ⟨C,hC,hd⟩ := delayed_depth hp hw hs.1 hc R hμ (min_le_left _ _)
  have hk := positive_index hs.1
  refine ⟨k*B+C,μ,by positivity,hμ,?_⟩
  intro T x u y hx hm ho h hh
  rw [add_mul,mul_assoc]
  refine hd hx ho h hh _ (by positivity) (fun _ => ?_)
  refine mul_le_mul_of_nonneg_left ((hb T ho.1.1 x hx hm).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)) hk.le
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul (min_le_right _ _) (by linarith only [hh.1,hh.2])
    hh.1 (half_pos (priceRate_pos hp hs.1)).le)

theorem succeeds.exit_depth (hs : succeeds P k φ) (hp : Model P) :
    ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ ∀ {T b u y}, b ∈ exitLabels P k φ →
      Optimal P T b u y → ∀ h ∈ Icc 0 T,
      dissipation P y u 0 (T-h) ≤ K*Real.exp (-μ*h) := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hm := comparison_mean hp hs.1 hs.2.2.1
  have hμ := lt_min (depthRate_pos hp hs.1) (priceRate_pos hp hs.1)
  have hk := positive_index hs.1
  have hM := zero_lt_one.trans_le (mass_one hp hs.1)
  refine ⟨k*|exitConstant hp k|+2*mass P k,_,by positivity,hμ,?_⟩
  intro T b u y hb ho h hh
  have he := exit_upper hp hs.1 hb.1 ho.1.1
  rw [hb.2,taper_right _ ho.1.1] at he
  refine (prefix_depth hp hm hw hs.1 hs.2.2.1 (fun _ => hs.below_value hp hw) ho hb.1 hh).trans ?_
  rw [add_mul,mul_assoc (k:ℝ)]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.mpr he).trans
      (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (abs_nonneg _))) hk.le
    rw [neg_mul,neg_mul]
    exact neg_le_neg (mul_le_mul (min_le_right _ _) hh.2 hh.1 (priceRate_pos hp hs.1).le)
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.1))) (by positivity)

end HeatRigidity
