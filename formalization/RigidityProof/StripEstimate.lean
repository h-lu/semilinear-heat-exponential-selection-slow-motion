module

public import RigidityProof.LinearWeight

/-!
## Compact support estimate on the reviewed H² Dirichlet graph
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Carleman

namespace Strip
variable {i : Fin g.n} {τ : ℝ} {f η : Space g → ℝ} {x z : H g}

def T (i : Fin g.n) (τ : ℝ) := times (plane_smooth i τ).continuous

theorem smooth_estimate (hg : Allowed g) (hf : Test (domain g) f) (i : Fin g.n) (hτ : 0 < τ) :
    τ*‖T i τ (field f hf.1.continuous)‖ ≤
      g.R * ‖T i τ (field (HeatSelection.lap f) (lap_smooth hf.1).continuous)‖ := by
  have ht : Test (domain g) (plane i τ*f) := by
    rw [mul_comm]; exact hf.mul (plane_smooth i τ)
  let d := field (partialAt i (plane i τ*f)) (smooth_partial ht.1 i).continuous
  let h := T i τ (field (HeatSelection.lap f) (lap_smooth hf.1).continuous)
  have he : ⟪d,h⟫_ℝ = (-2*τ)*‖d‖^2 := by
    unfold h T d
    rw [conjugate_field hf.1 i τ,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,lap_orthogonal ht i,gradient_orthogonal ht i,
      real_inner_self_eq_norm_sq,zero_add,mul_zero,zero_add]
  have hi : 2*τ*‖d‖ ≤ ‖h‖ := by
    by_cases hz : d = 0
    · rw [hz,norm_zero,mul_zero]; exact norm_nonneg _
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    linarith only [he,neg_le_abs ⟪d,h⟫_ℝ,abs_real_inner_le_norm d h]
  rw [T,times_field]
  exact (mul_le_mul_of_nonneg_left (ht.poincare hg i) hτ.le).trans (by
    change τ*(2*g.R*‖d‖) ≤ g.R*‖h‖
    linarith only [mul_le_mul_of_nonneg_left hi hg.outer_pos.le])

theorem localized (hg : Allowed g) (he : Test (domain g) η) (hd : Dirichlet x z)
    (i : Fin g.n) (hτ : 0 < τ) :
    τ*‖T i τ (times he.1.continuous x)‖ ≤ g.R*‖T i τ (lapOp hg he.1 z)‖ := by
  refine dirichlet_induction (Q := fun y w =>
    τ*‖T i τ (times he.1.continuous y)‖ ≤ g.R*‖T i τ (lapOp hg he.1 w)‖) hg ?_ ?_ hd
  · intro φ hφ
    have hw : ContDiff ℝ ∞ (wall g*φ) := (wall_smooth g).mul hφ
    rw [times_field,lapOp_field hg he.1 hw (wall_dirichlet hg hφ)]
    exact smooth_estimate hg (he.mul hw) i hτ
  intro Y Z y w h hy hz
  exact le_of_tendsto_of_tendsto'
    ((((T i τ).continuous.tendsto _).comp
      (((times he.1.continuous).continuous.tendsto _).comp hy)).norm.const_mul τ)
    ((((T i τ).continuous.tendsto _).comp
      (((lapOp hg he.1).continuous.tendsto _).comp hz)).norm.const_mul g.R) h

theorem cutoff (hg : Allowed g) :
    ∃ η : Space g → ℝ, ∃ h : Test (domain g) η, ∀ x : H g, Switch.inside hg x = x →
      times h.1.continuous x = x := by
  have hl : 0 < g.R^2-g.r^2 := sub_pos.mpr (pow_lt_pow_left₀ hg.2.2.2 hg.2.2.1.le (by norm_num))
  obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.atTop_mul_const hl).eventually
    (eventually_ge_atTop 2) |>.exists
  refine ⟨inside g n,inside_test hg n,?_⟩
  intro x hx
  apply Lp.ext
  filter_upwards [times_ae (inside_test hg n).1.continuous x,Switch.inside_ae hg x] with ξ he hi
  rw [hx] at hi
  rw [he]
  by_cases h : ξ ∈ actuator g
  · have hm : ‖ξ‖ < g.r := mem_ball_zero_iff.mp h
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm.le 2)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [inside_apply,Real.smoothTransition.one_of_one_le (by
      unfold wall; linarith only [hn,hh]),one_mul]
  rw [indicator_of_notMem h,zero_mul] at hi
  rw [hi,mul_zero]

theorem estimate (hg : Allowed g) (hd : Dirichlet x z) (hx : Switch.inside hg x = x)
    (i : Fin g.n) (hτ : 0 < τ) :
    τ*‖T i τ x‖ ≤ g.R*‖T i τ z‖ := by
  obtain ⟨η,he,hh⟩ := cutoff hg
  have hw := weighted_graph hg he.1 hd
  have hi := localized hg he hd i hτ
  rw [hh x hx] at hw hi
  rwa [hw.unique hd] at hi

end Strip

end HeatRigidity
