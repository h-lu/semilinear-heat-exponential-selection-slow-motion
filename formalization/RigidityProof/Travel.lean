module

public import RigidityProof.TravelStep

/-!
## Concatenated heat paths and their finite values
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k n : ℕ} {φ : H g → ℝ} {ε T R K : ℝ} {x c : H g} {b : ℕ → H g}
  {u : Input g} {y : Path g}

theorem steady_input_cap (hp : Model P) (hc : c ∈ wells P) :
    ‖steadyInput P c‖ ≤ (scales P).cap :=
  (le_add_of_nonneg_left zero_le_one).trans (input_in_cap hp (steadyInput_mem hc))

theorem travel (hp : Model P) (hc : comparison P k φ)
    (hb : ∀ i, b i ∈ wells P) (hd : ∀ i, ‖b i - b (i+1)‖ ≤ ε) (n : ℕ) :
    ∃ u y, Heat P (n:ℝ) (b 0) u y ∧ (∀ᵐ r ∂dt 0 n, ‖u r‖ ≤ (scales P).cap) ∧
      ‖y n-b n‖ ≤ travelFactor g * ε ∧
      cost P n u y - m P*n + charge φ (b n) (steadyPrice P (b n)) (y n) ≤
        φ (b 0) + n*(travelCost P k*ε^2) := by
  induction n with
  | zero =>
    have he := (norm_nonneg _).trans (hd 0)
    rw [Nat.cast_zero]
    refine ⟨_,_,(steadyInput_mem (hb 0)).1.heat hp.geometry le_rfl,
      Eventually.of_forall fun _ => steady_input_cap hp (hb 0),?_,?_⟩
    · simpa using mul_nonneg (travelFactor_pos hp).le he
    simp [charge,cost,dt_same]
  | succ n ih =>
    obtain ⟨u,y,hy,hu,he,hi⟩ := ih
    let v := fun _ : ℝ => steadyInput P (b n)
    obtain ⟨z,hz,_⟩ := hp.heat_exists zero_le_one (y n) (u := v) (memLp_const _)
    have hv := join_input_le hy.1 hz.1 hu
      (show ∀ᵐ r ∂dt 0 1, ‖v r‖ ≤ (scales P).cap from
        Eventually.of_forall fun _ => steady_input_cap hp (hb n))
    rw [Nat.cast_succ]
    refine ⟨_,_,hy.join hz hp,hv,?_,?_⟩
    · rw [hy.join_end hz]
      exact travel_error hp (hb n) hz he (hd n)
    rw [hy.join_end hz,hy.join_cost hz hp]
    have hs := travel_step hp hc (hb n) (hb (n+1)) hz
      (travel_range hp (hb 0) hy hz hv) he (hd n)
    unfold v
    linarith only [hi,hs]

def excessLip (P : Problem g) (R K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {T : ℝ} {x c : H g}, 0 ≤ T → BoundedBy x R → BoundedBy c R →
    excessValue P x T - excessValue P c T ≤ K * ‖x-c‖

theorem excess_lip (hp : Model P) (hR : 0 ≤ R) : ∃ K, excessLip P R K := by
  obtain ⟨K,hK,he⟩ := hp.value_lipschitz _ (mul_nonneg (vΩ_nonneg g) hR)
  refine ⟨K,hK,fun hT hx hc => ?_⟩
  rw [excessValue,excessValue,sub_sub_sub_cancel_right,← dist_eq_norm]
  exact (le_abs_self _).trans (he hT (state_norm hx) (state_norm hc))

theorem travel_terminal (hp : Model P) (hc : c ∈ wells P)
    (hl : excessLip P (Yc P) K) (hT : 0 ≤ T) (hx : BoundedBy x (Yc P))
    (he : ‖x-c‖ ≤ travelFactor g * ε) :
    excessValue P x T - excessValue P c T - ⟪steadyPrice P c,x-c⟫_ℝ ≤
      (K+Pm P)*travelFactor g*ε := by
  have hi := triple_adjoint_le hp (steadyTriple hp hc)
  have hs : ‖steadyPrice P c‖ ≤ Pm P :=
    ((le_add_of_nonneg_left (supSize_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans hi
  have hh := (real_inner_le_norm (steadyPrice P c) (c-x)).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  rw [norm_sub_rev,← neg_sub x c,inner_neg_right] at hh
  have hm : 0 ≤ Pm P := adjointSizes_nonneg hp
  linarith only [hl.2 hT hx (well_Yc hp hc),hh,
    mul_le_mul_of_nonneg_left he (add_nonneg hl.1 hm)]


theorem travel_bound (hp : Model P) (hc : comparison P k φ)
    (hl : excessLip P (Yc P) K) (hb : ∀ i, b i ∈ wells P)
    (hd : ∀ i, ‖b i-b (i+1)‖ ≤ ε) (n : ℕ) (hT : 0 ≤ T) :
    excessValue P (b 0) (n+T) - φ (b 0) ≤ excessValue P (b n) T - φ (b n) +
      n*(travelCost P k*ε^2)+(K+Pm P)*travelFactor g*ε := by
  obtain ⟨u,y,hy,hu,he,hi⟩ := travel hp hc hb hd n
  have hr := capped_replay hp hy (well_in_cap hp (hb 0)) hu n (right_mem_Icc.mpr hy.1)
  have hh := travel_terminal hp (hb n) hl hT hr he
  unfold excessValue at hh ⊢
  unfold charge at hi
  linarith only [hy.join_value hp hT,hi,hh]

variable {L t : ℝ}

theorem travel_div (hp : Model P) (hc : comparison P k φ) (hl : excessLip P (Yc P) K)
    (h : Travels (wells P) x c L) (hn : 0 < n) (hT : 0 ≤ T) :
    excessValue P x (n+T) - φ x ≤ excessValue P c T - φ c +
      (travelCost P k * L^2 + (K+Pm P)*travelFactor g*L) / n := by
  obtain ⟨b,hb,h₀,h₁,hd⟩ := h.steps hn
  have hh := travel_bound hp hc hl hb hd n hT
  rw [h₀,h₁,add_assoc] at hh
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine hh.trans_eq ?_
  congr 1
  field_simp

theorem taper_div {a C : ℝ} (ha : 0 < a) (hT : 0 < T) (ht : T/2 ≤ t) :
    C * taper a t ≤ (2*|C|/a) / T := by
  rw [taper_right a ((half_pos hT).le.trans ht),neg_mul,Real.exp_neg,← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans ?_
  have he : a*(T/2) ≤ Real.exp (a*t) :=
    (mul_le_mul_of_nonneg_left ht ha.le).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) he).trans_eq (by field_simp)

theorem succeeds.well_upper (hs : succeeds P k φ) (hp : Model P) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ x ∈ wells P,
      excessValue P x T - φ x ≤ C/T := by
  obtain ⟨L,hL,h⟩ := hs.routes hp
  obtain ⟨K,hK⟩ := excess_lip hp ((zero_le_one.trans (cap_one hp)).trans (cap_le_Yc hp))
  let M := travelCost P k * L^2 + (K+Pm P)*travelFactor g*L
  let N := 2*|exitConstant hp k| / priceRate P k
  have hM : 0 ≤ M := by
    have := hK.1
    have : 0 ≤ Pm P := adjointSizes_nonneg hp
    have := travelFactor_pos hp
    have := travelCost_nonneg hp k
    unfold M
    positivity
  have hN : 0 ≤ N := div_nonneg (by positivity) (priceRate_pos hp hs.1).le
  refine ⟨N+4*M+1,by positivity,fun T hT x hx => ?_⟩
  let n := ⌊T/2⌋₊
  have hT' : 0 < T := by linarith
  have hn : T/4 ≤ (n:ℝ) := by
    have hi : T/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have ht : T/2 ≤ T-n := by linarith [show (n:ℝ) ≤ T/2 from Nat.floor_le (by positivity)]
  have ht' := (half_pos hT').le.trans ht
  obtain ⟨c,hc,hc'⟩ := h x hx
  have he := travel_div hp hs.2.2.1 hK hc' (n := n) (by exact_mod_cast hn') ht'
  rw [add_sub_cancel] at he
  have hi := exit_upper hp hs.1 hc.1 ht'
  rw [hc.2] at hi
  have hh : M/n ≤ 4*M/T :=
    (div_le_div_of_nonneg_left hM (by positivity) hn).trans_eq (by ring)
  have hc'' : exitConstant hp k * taper (priceRate P k) (T-n) ≤ N/T :=
    taper_div (priceRate_pos hp hs.1) hT' ht
  refine he.trans ?_
  change excessValue P c _ - φ c + M/n ≤ _
  rw [add_div _ 1,add_div N]
  linarith only [hi,hh,hc'',show 0 ≤ 1/T by positivity]

end HeatRigidity
