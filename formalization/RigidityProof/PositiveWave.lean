module

public import RigidityProof.PolynomialLine

/-!
## Nonnegativity of the actual harmonic cost from the equality of long-run means
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {b r x y p q f j h k z w : H g} {u v : U g}
  {J : Linearized P b r} {hp : Model P} {hg : Allowed g} {ν δ K C : ℝ}

theorem positive {a : U g} (hp : Model P) (hm : rho P = m P)
    (ht : Triple P b a r)
    (he : Harmonic J ν (inject hp.geometry u) (inject hp.geometry v) x y) :
    0 ≤ harmonicCost J u v x y := by
  obtain ⟨C,hC,hc⟩ := ht.two_phases hp he
  obtain ⟨T,hT,hw⟩ := wave_period ν 1
  have ht' := zero_lt_one.trans hT
  have hh {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) :
      0 ≤ harmonicCost J u v x y + 2*C*ε := by
    obtain ⟨Y,hy,_⟩ := hp.loop_exists ht' (affine_mem (wave_cont ν u v) a ε T)
    obtain ⟨Z,hz,_⟩ := hp.loop_exists ht' (affine_mem (wave_cont ν v (-u)) a ε T)
    have hi := hc hT.le hw hε.le h₁ hy hz
    apply nonneg_of_mul_nonneg_right _ (mul_pos ht' (pow_pos hε 2))
    linarith only [hi,hp.rho_eq_iff.mp hm _ _ _ hy,hp.rho_eq_iff.mp hm _ _ _ hz]
  have hl := (Interpolation.mesh_tendsto.const_mul (2*C)).const_add (harmonicCost J u v x y)
  rw [mul_zero,add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun i =>
    hh (Interpolation.mesh_pos i) (Interpolation.mesh_le i))

def mismatch (hg : Allowed g) (u : U g) (p : H g) := u + cut (du_le_dx hg) p

def trial (hg : Allowed g) (δ : ℝ) (u : U g) (p : H g) :=
  u - δ • mismatch hg u p

def work (hg : Allowed g) (u : U g) (x p f h : H g) :=
  ⟪u,mismatch hg u p⟫_ℝ - ⟪f,p⟫_ℝ - ⟪x,h⟫_ℝ

theorem trial_sq (hg : Allowed g) (δ : ℝ) (u : U g) (p : H g) :
    ‖trial hg δ u p‖^2 + 2*⟪inject hg (trial hg δ u p),p⟫_ℝ - ⟪inject hg u,p⟫_ℝ =
    ⟪u,mismatch hg u p⟫_ℝ + (δ^2-2*δ)*‖mismatch hg u p‖^2 := by
  rw [trial,inject_inner,inject_inner,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,real_inner_smul_right,inner_sub_left,real_inner_smul_left]
  have he : ⟪u,mismatch hg u p⟫_ℝ = ‖u‖^2+⟪u,cut (du_le_dx hg) p⟫_ℝ := by
    rw [mismatch,inner_add_right,real_inner_self_eq_norm_sq]
  have hh := real_inner_self_eq_norm_sq (mismatch hg u p)
  conv_lhs at hh => lhs; rw [mismatch]
  rw [inner_add_left,real_inner_comm (mismatch hg u p) (cut _ p)] at hh
  linear_combination -he - 2*δ*hh

end Variation

end HeatRigidity
