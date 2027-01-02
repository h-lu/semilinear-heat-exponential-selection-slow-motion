module

public import RigidityProof.PhaseArc

/-!
## Uniform quadratic error of the Hamiltonian field near a steady pair
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton

variable {R S δ : ℝ} {b : H g} {X Y : E g}

theorem field_error (hp : Model P) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {b : H g} (J : Linearized P b (steadyPrice P b))
      {X : E g} {δ : ℝ}, label P b ∈ box g R → X ∈ box g R →
      PairBound (X-label P b) δ → 0 ≤ δ →
      ‖field hp X-field hp (label P b)-frame hp.geometry J (X-label P b)‖ ≤ K*δ^2 := by
  obtain ⟨L,hL,hf⟩ := hp.taylor_bound R
  obtain ⟨M,hM,hm⟩ := rem₁_bound (hp.smooth.deriv' (n := 2)) R
  obtain ⟨N,hn⟩ := (hp.smooth.deriv' (n := 2)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  let A := (N:ℝ)+M*R
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨1+(L+A)*‖ones g‖,by positivity,?_⟩
  intro b J X δ hb hx hd hδ
  have hd₁ : BoundedBy (X.1-b) δ := hd.1
  have hd₂ : BoundedBy (X.2-(-steadyPrice P b)) δ := hd.2
  have hb₁ : BoundedBy b R := hb.1
  have hb₂ : BoundedBy (-steadyPrice P b) R := hb.2
  have hu : (L+A)*‖ones g‖*δ^2 ≤ (1+(L+A)*‖ones g‖)*δ^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  apply le_trans _ hu
  rw [mul_right_comm,add_mul,add_mul]
  apply max_le
  · apply le_add_of_le_of_nonneg _ (by positivity)
    simp only [Prod.fst_sub,frame,blocks_apply,field,label,map_sub]
    rw [show inside hp.geometry X.2-react P X.1-(inside hp.geometry (-steadyPrice P b)-
      react P b)-(inside hp.geometry X.2-J.Q X.1-
      (inside hp.geometry (-steadyPrice P b)-J.Q b)) = J.Q X.1-J.Q b-(react P X.1-react P b) by abel,← map_sub]
    exact hf.field J hb₁ hx.1 hL hd₁ (reaction hp hb₁) (reaction hp hx.1)
  apply le_add_of_nonneg_of_le (by positivity)
  suffices h : BoundedBy ((field hp X).2-(field hp (label P b)).2-
      (J.M (X.1-b)+J.Q (X.2-(-steadyPrice P b)))) (A*δ^2) from h.norm_le
  let c := -steadyPrice P b
  filter_upwards [hx.1,hb₁,hb₂,hd₁,hd₂,field_ae hp hx.1,field_ae hp hb.1,J.weight (X.1-b),
    J.potential (X.2-c),Lp.coeFn_sub X.1 b,Lp.coeFn_sub X.2 c,Lp.coeFn_neg (steadyPrice P b),
    Lp.coeFn_add (J.M (X.1-b)) (J.Q (X.2-c)),Lp.coeFn_sub (field hp X).2 (field hp (label P b)).2,
    Lp.coeFn_sub ((field hp X).2-(field hp (label P b)).2)
      (J.M (X.1-b)+J.Q (X.2-c))] with ξ hx hb hc h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ he hi hj
  have hh := hn.dist_le_mul _ (abs_le.mp hx) _ (abs_le.mp hb)
  simp only [Real.dist_eq] at hh
  change |(X.2-c) ξ| ≤ δ at h₂
  rw [h₇,Pi.sub_apply] at h₁
  rw [h₈,Pi.sub_apply] at h₂
  have ht := (hm _ _ hb hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) hM)
  change (field hp (label P b)).2 ξ = deriv P.f (b ξ)*c ξ + source P b ξ at h₄
  change |c ξ| ≤ R at hc
  have hc' : c ξ = -steadyPrice P b ξ := h₉
  let m := (exterior g).indicator (fun _ => P.β) ξ
  have hs := source_diff (P := P) (x := X.1) (a := b) ξ
  change |((field hp X).2-(field hp (label P b)).2-(J.M (X.1-b)+J.Q (X.2-c))) ξ| ≤ _
  simp only [hj,hi,he,Pi.sub_apply,Pi.add_apply,h₃,h₄,h₅,h₆,h₇,h₈,multiplier]
  rw [show deriv P.f (X.1 ξ)*X.2 ξ+source P X.1 ξ-(deriv P.f (b ξ)*c ξ+source P b ξ)-
      ((m-deriv (deriv P.f) (b ξ)*steadyPrice P b ξ)*(X.1 ξ-b ξ)+
        deriv P.f (b ξ)*(X.2 ξ-c ξ)) =
      (deriv P.f (X.1 ξ)-deriv P.f (b ξ))*(X.2 ξ-c ξ)+rem₁ (deriv P.f) (b ξ) (X.1 ξ)*c ξ by
    unfold m rem₁; rw [hc']; linarith only [hs]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hh' := hh.trans (mul_le_mul_of_nonneg_left h₁ N.coe_nonneg)
  refine (add_le_add (mul_le_mul hh' h₂ (abs_nonneg _) (by positivity))
    (mul_le_mul ht hc (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold A
  ring

end Hamilton

end HeatRigidity
