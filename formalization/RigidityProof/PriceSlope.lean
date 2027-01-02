module

public import RigidityProof.Caps
public import RigidityProof.UniformFrame

/-!
## Spatial derivative and steady graph constants in Appendix B

The estimate sharp_adjoint specializes HeatProof.AdjointDecay at the first
eigenvalue, using the supremum of |f''| on the prescribed replay range.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds

def M₂ (P : Problem g) :=
  sSup ((fun s => |deriv (deriv P.f) s|) '' Icc (-(Yc P)) (Yc P))

theorem M₂_nonneg (P : Problem g) : 0 ≤ M₂ P := abs_max_nonneg _ _

theorem slope (hp : Model P) {s t : ℝ} (hs : |s| ≤ Yc P) (ht : |t| ≤ Yc P) :
    |deriv P.f s - deriv P.f t| ≤ M₂ P * |s-t| := by
  have hd : ContDiff ℝ 2 (deriv P.f) := hp.smooth.deriv' (n := 2)
  have hc := (hd.continuous_deriv (by norm_num)).abs
  have hi := (isCompact_Icc (a := -(Yc P)) (b := Yc P)).image hc
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt)
    (fun r hr => le_csSup hi.bddAbove ⟨r,hr,rfl⟩) (abs_le.mp ht) (abs_le.mp hs)

theorem cap_le_Yc (hp : Model P) : cap P ≤ Yc P :=
  le_mul_of_one_le_left (zero_le_one.trans (cap_one hp))
    (le_add_of_nonneg_right (H₀_nonneg _))

theorem Pm_le (hp : Model P) : Pm P ≤ Pc P :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp.beta_pos.le (H₀_nonneg _))
    (add_nonneg (mul_nonneg (vΩ_nonneg _) (zero_le_one.trans (cap_one hp))) (Z₀_nonneg _)))

theorem d₀_pos (hp : Model P) : 0 < d₀ P := div_pos (D_pos hp) (lam_pos hp.geometry)

theorem well_Yc (hp : Model P) {b : H g} (hb : b ∈ wells P) : BoundedBy b (Yc P) :=
  (inCap_bound (well_in_cap hp hb)).mono (cap_le_Yc hp)

theorem sharp_adjoint (hp : Model P) {x a p b v l w : H g}
    (hx : BoundedBy x (Yc P)) (ha : BoundedBy a (Yc P)) (hb : BoundedBy b (Pc P))
    (he : ∀ᵐ ξ ∂dx g, -v ξ - l ξ + deriv P.f (x ξ) * p ξ = source P x ξ)
    (he' : ∀ᵐ ξ ∂dx g, -w ξ + deriv P.f (a ξ) * b ξ = source P a ξ)
    (hd : Dirichlet (p-b) (l-w)) :
    lam g*‖p-b‖^2 + ⟪p-b,-v⟫_ℝ ≤ ‖p-b‖ * (D P * ‖x-a‖) := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient (Yc P)
  have hf : ‖-v-(l-w)+Q.act x (p-b)‖ ≤ D P*‖x-a‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hx,ha,hb,he,he',Lp.coeFn_sub x a,Lp.coeFn_sub p b,
      Lp.coeFn_sub (-v) (l-w),Lp.coeFn_neg v,Lp.coeFn_sub l w,Q.act_ae x (p-b),
      Lp.coeFn_add (-v-(l-w)) (Q.act x (p-b))] with ξ hx ha hb he he' h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have h₈ := slope hp hx ha
    have h₉ : |(exterior g).indicator (fun _ => P.β) ξ| ≤ P.β := by
      by_cases hi : ξ ∈ exterior g <;> simp [hi,abs_of_pos hp.beta_pos,hp.beta_pos.le]
    simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Real.norm_eq_abs,
      hQ _ hx]
    rw [show -v ξ-(l ξ-w ξ)+deriv P.f (x ξ)*(p ξ-b ξ) =
      (source P x ξ - source P a ξ) - (deriv P.f (x ξ)-deriv P.f (a ξ))*b ξ
      by linarith only [he,he'],source_diff]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right h₉ (abs_nonneg _))
      (mul_le_mul h₈ hb (abs_nonneg _) (mul_nonneg (M₂_nonneg P) (abs_nonneg _)))).trans_eq ?_
    change _ = (P.β + Pc P*M₂ P)*_
    ring
  have hi := (real_inner_le_norm (p-b) _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  rw [inner_add_right,inner_sub_right] at hi
  unfold lam
  linarith only [hi,sharp_energy hp.geometry hd,Q.act_nonneg x (p-b)]

variable {a b : H g}

theorem price_slope (hp : Model P) (ha : a ∈ wells P) (hb : b ∈ wells P) :
    ‖steadyPrice P a - steadyPrice P b‖ ≤ d₀ P * ‖a-b‖ := by
  have ht := steadyTriple hp hb
  obtain ⟨l,hl,he⟩ := (steadyTriple hp ha).2.1
  obtain ⟨w,hw,he'⟩ := ht.2.1
  have H := sharp_adjoint hp (v := 0) (well_Yc hp ha) (well_Yc hp hb)
    ((triple_adjoint_bound hp ht).mono (Pm_le hp))
    (by filter_upwards [he,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h hz; rw [hz]; simpa using h)
    he' (hl.sub hw)
  rw [neg_zero,inner_zero_right,add_zero] at H
  rcases (norm_nonneg (steadyPrice P a - steadyPrice P b)).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (d₀_pos hp).le (norm_nonneg _)
  rw [d₀,div_mul_eq_mul_div,le_div_iff₀ (lam_pos hp.geometry)]
  exact le_of_mul_le_mul_left (by linarith only [H]) h

theorem input_slope (hp : Model P) (ha : a ∈ wells P) (hb : b ∈ wells P) :
    ‖steadyInput P a - steadyInput P b‖ ≤ d₀ P * ‖a-b‖ := by
  rw [(steadyTriple hp ha).feedback hp,(steadyTriple hp hb).feedback hp,
    neg_sub_neg, norm_sub_rev,← map_sub]
  exact (norm_cut_le _ _).trans (price_slope hp ha hb)

end Bounds

end HeatRigidity
