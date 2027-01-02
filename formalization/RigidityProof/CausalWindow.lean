module

public import RigidityProof.RemainderMass

/-!
## A uniform finite horizon detecting every nonzero early deviation
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Axis Hamilton Switch.Spectral

namespace Variation

variable {x p f h : Path g} {b r : H g} {J : Linearized P b r} {hg : Allowed g}
  {R L A ε a : ℝ}

theorem Piece.scale_feedback (d : Piece hg J 0 R x p (feedback hg p) f h) (c : ℝ) :
    Piece hg J 0 R (c • x) (c • p) (feedback hg (c • p)) (c • f) (c • h) := by
  have he : feedback hg (c • p) = c • feedback hg p := by
    funext t
    simp only [feedback,Pi.smul_apply,map_smul,smul_neg]
  obtain ⟨v,l,hv,hf⟩ := d.state
  obtain ⟨q,j,hq,hh⟩ := d.dual
  rw [he]
  refine ⟨d.order,d.control.const_smul _,d.forward.const_smul _,d.backward.const_smul _,
    ⟨_,_,hv.scale c,?_⟩,_,_,hq.scale c,?_⟩
  · filter_upwards [hf] with t ht
    simp only [Pi.smul_apply,map_smul,← smul_sub,← smul_add,ht]
  filter_upwards [hh] with t ht
  simp only [Pi.smul_apply,map_smul,← smul_neg,← smul_sub,← smul_add,ht]

theorem Piece.normalize (d : Piece hg J 0 R x p (feedback hg p) f h)
    (ha : 0 < a) (hx : x 0 = 0)
    (hb : ∀ t ∈ Icc 0 R, ‖x t‖ ≤ A*a ∧ ‖p t‖ ≤ A*a)
    (he : (∫ t, pairSq (f t) (h t) ∂dt 0 R) ≤ 2*A^2/R^3*a^2) :
    Approx hg J R A (a⁻¹ • x) (a⁻¹ • p) := by
  refine ⟨by rw [Pi.smul_apply,hx,smul_zero],?_,_,_,d.scale_feedback a⁻¹,?_⟩
  · intro t ht
    simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_le_iff₀ ha,mul_comm a A]
    exact hb t ht
  simp only [Pi.smul_apply,pairSq_smul,integral_const_mul,inv_pow]
  rw [inv_mul_le_iff₀ (by positivity),mul_comm (a^2)]
  exact he

theorem causal_window (hp : Model P) (hm : rho P = m P) (hA : 0 ≤ A)
    (L : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, L ≤ R ∧ 1 ≤ R ∧ ∀ {b : H g} {x p : Path g}, ∀ hb : b ∈ wells P,
      Approx hp.geometry (jet hp b hb) R A x p →
      ∀ t ∈ Icc 0 L, ‖x t‖ ≤ ε := by
  obtain ⟨L₀,D,hL₀,hD,he⟩ := causal hp hm hA
  let n := multiplicity P
  have hn : 0 < n := multiplicity_pos hp
  let B := max (max L L₀) (max 2 (D/ε^2))
  have hl : L ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hL : L₀ ≤ B := (le_max_right ..).trans (le_max_left ..)
  have h₁ := hL₀.trans hL
  have hB := zero_lt_one.trans_le h₁
  have h₂ : 2 ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hd : D ≤ ε^2*B := (div_le_iff₀' (by positivity)).mp
    ((le_max_right ..).trans (le_max_right ..) : D/ε^2 ≤ B)
  let R := B^(2*n+1)
  have hR : 2*B ≤ R := by
    unfold R
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (h₂.trans (le_self_pow₀ h₁ (by omega))) hB.le
  have hr : B ≤ R := by linarith
  refine ⟨R,hl.trans hr,h₁.trans hr,?_⟩
  intro b x p hb hx t ht
  apply le_of_sq_le_sq _ hε.le
  refine ((he hb hL hR le_rfl hx).1 _ (Icc_subset_Icc_right hl ht)).trans ?_
  rw [div_le_iff₀ (hB.trans_le hr)]
  exact (mul_le_mul_of_nonneg_right hd (sq_nonneg (B^n))).trans_eq (by
    unfold R n; rw [pow_succ B,mul_comm (2:ℕ),pow_mul]; ring)

end Variation

end HeatRigidity
