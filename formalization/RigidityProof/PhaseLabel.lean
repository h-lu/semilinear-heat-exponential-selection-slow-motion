module

public import RigidityProof.PhaseTaylor
public import RigidityProof.Superposition

/-!
## Spatial and operator norm continuity along the compact family of steady triples
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Bounds

namespace Hamilton

variable {S R δ : ℝ} {b c : H g} {X : E g}

theorem label_bound (hp : Model P) (hb : b ∈ wells P) (hc : c ∈ wells P) :
    ‖label P b-label P c‖ ≤ (1+d₀ P)*‖b-c‖ := by
  have hd := d₀_pos hp
  simp only [label,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,neg_sub_neg,norm_sub_rev
    (steadyPrice P c)]
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    ((price_slope hp hb hc).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))

theorem label_cont (hp : Model P) : ContinuousOn (label P) (wells P) := by
  have hd := d₀_pos hp
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨1+d₀ P,by positivity⟩)
    (fun _ hb _ hc => by rw [dist_eq_norm,dist_eq_norm]; exact label_bound hp hb hc)).continuousOn

theorem stationary_spatial {A B : E g} {K : ℝ} (hg : Allowed g) (h : Graph 0 A (-B))
    (hK : 0 ≤ K) (he : ‖B‖ ≤ K*‖A‖) :
    PairBound A (nashFactor g*(1+10*K)*‖A‖) := by
  have ha : Arc 0 univ (fun _ => A) (fun _ => B) := Arc.stationary h
  convert ha.spatial (t := 0) hg (subset_univ _) (mul_nonneg hK (norm_nonneg A))
    (fun _ _ => le_rfl) (fun _ _ => by simpa [total] using he) using 1
  unfold smoothSize
  ring

theorem label_spatial (hp : Model P) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ wells P, ∀ c ∈ wells P,
      PairBound (label P b-label P c) (K*‖b-c‖) := by
  obtain ⟨K,hK,he⟩ := field_lip hp (size P 0)
  have hn := nashFactor_pos g
  have hd := d₀_pos hp
  refine ⟨nashFactor g*(1+10*K)*(1+d₀ P),by positivity,fun b hb c hc => ?_⟩
  have hh := (steady hp hb).sub (steady hp hc)
  rw [← neg_sub'] at hh
  exact (stationary_spatial hp.geometry hh hK.le
    (he _ (mem_size hp hb _) _ (mem_size hp hc _))).mono (by
      rw [mul_assoc _ (1+d₀ P)]
      exact mul_le_mul_of_nonneg_left (label_bound hp hb hc) (by positivity))

theorem linearized_lip (hp : Model P) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {b c : H g} {δ : ℝ}
      (J : Linearized P b (steadyPrice P b)) (L : Linearized P c (steadyPrice P c)),
      label P b ∈ box g R → label P c ∈ box g R → PairBound (label P b-label P c) δ →
      0 ≤ δ → ‖J.Q-L.Q‖ ≤ K*δ ∧ ‖J.M-L.M‖ ≤ K*δ := by
  have hf := hp.smooth.deriv' (n := 2)
  have hf' := hf.deriv' (n := 1)
  obtain ⟨A,ha⟩ := hf.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  obtain ⟨B,hb⟩ := hf'.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf'.continuous.continuousOn
  let K := 1+(A:ℝ)+B*R+|C|
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro b c δ J L h₁ h₂ h₃ hδ
  have hx : BoundedBy b R := h₁.1
  have hy : BoundedBy c R := h₂.1
  have hp' : BoundedBy (steadyPrice P b) R := by
    simpa only [neg_neg] using bounded_neg (show BoundedBy (-steadyPrice P b) R from h₁.2)
  have hq : BoundedBy (steadyPrice P c-steadyPrice P b) δ := by
    rw [← neg_sub_neg]
    exact h₃.2
  constructor
  · apply Elliptic.op_bound (Elliptic.op_diff J.potential L.potential) (by positivity)
    filter_upwards [hx,hy,show BoundedBy (b-c) δ from h₃.1,Lp.coeFn_sub b c] with ξ h₁ h₂ hd he
    rw [he,Pi.sub_apply] at hd
    have hi := ha.dist_le_mul _ (abs_le.mp h₁) _ (abs_le.mp h₂)
    rw [Real.dist_eq,Real.dist_eq] at hi
    exact hi.trans (mul_le_mul (by unfold K; linarith [mul_nonneg B.coe_nonneg hR,abs_nonneg C])
      hd (abs_nonneg _) hk.le)
  apply Elliptic.op_bound (Elliptic.op_diff J.weight L.weight) (by positivity)
  filter_upwards [hx,hy,hp',hq,show BoundedBy (b-c) δ from h₃.1,Lp.coeFn_sub b c,
    Lp.coeFn_sub (steadyPrice P c) (steadyPrice P b)] with ξ h₁ h₂ hp hq hd he hf
  rw [he,Pi.sub_apply] at hd
  rw [hf,Pi.sub_apply] at hq
  have hi := hb.dist_le_mul _ (abs_le.mp h₁) _ (abs_le.mp h₂)
  rw [Real.dist_eq,Real.dist_eq] at hi
  have ht : |deriv (deriv P.f) (c ξ)| ≤ |C| := (hc _ (abs_le.mp h₂)).trans (le_abs_self C)
  rw [multiplier,multiplier,sub_sub_sub_cancel_left,
    show deriv (deriv P.f) (c ξ)*steadyPrice P c ξ-deriv (deriv P.f) (b ξ)*steadyPrice P b ξ =
      deriv (deriv P.f) (c ξ)*(steadyPrice P c ξ-steadyPrice P b ξ)-
      (deriv (deriv P.f) (b ξ)-deriv (deriv P.f) (c ξ))*steadyPrice P b ξ by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  unfold K
  linarith only [mul_le_mul ht hq (abs_nonneg _) (abs_nonneg _),
    mul_le_mul (hi.trans (mul_le_mul_of_nonneg_left hd B.coe_nonneg)) hp (abs_nonneg _)
      (by positivity),hδ,mul_nonneg A.coe_nonneg hδ]

def jet (hp : Model P) (b : H g) (hb : b ∈ wells P) : Linearized P b (steadyPrice P b) :=
  Classical.choice ((steadyTriple hp hb).linearized hp)

def coeff (hp : Model P) (b : H g) : Op g × Op g :=
  if hb : b ∈ wells P then ((jet hp b hb).Q,(jet hp b hb).M) else 0

def V (hp : Model P) (b : H g) : Mat g :=
  blocks hp.geometry (coeff hp b).1 (coeff hp b).2

theorem V_eq (hp : Model P) (hb : b ∈ wells P) :
    V hp b = frame hp.geometry (jet hp b hb) := by
  rw [V,coeff,dite_eq_left hb]; rfl

theorem coeff_cont (hp : Model P) : ContinuousOn (coeff hp) (wells P) := by
  obtain ⟨K,hK,h⟩ := linearized_lip hp (size P 0) (le_max_left ..)
  obtain ⟨A,hA,he⟩ := label_spatial hp
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K*A,by positivity⟩) ?_).continuousOn
  intro b hb c hc
  rw [dist_eq_norm,dist_eq_norm,coeff,coeff,dite_eq_left hb,dite_eq_left hc]
  change _ ≤ K*A*_
  rw [mul_assoc]
  exact max_le_iff.mpr (h (jet hp b hb) (jet hp c hc) (mem_size hp hb _)
    (mem_size hp hc _) (he _ hb _ hc) (by positivity))

theorem V_cont (hp : Model P) : ContinuousOn (V hp) (wells P) :=
  (blocks_cont hp.geometry).comp_continuousOn (coeff_cont hp)

end Hamilton

end HeatRigidity
