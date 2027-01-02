module

public import RigidityProof.PieceJoin

/-!
## From the work estimate to the true coupled residual in time
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K C : ℝ} {x p f h v q l j : Path g} {u : Input g}
  {b r : H g} {J : Linearized P b r} {hg : Allowed g} {hp : Model P}

variable {B : ℝ}

def trueForce (hg : Allowed g) (u : Input g) (p f : Path g) : Path g :=
  fun t => inject hg (controlGradient hg u p t)+f t

theorem Piece.true_mem (d : Piece hg J s T x p u f h) :
    MemLp (trueForce hg u p f) 2 (dt s T) :=
  ((inject hg).toContinuousLinearMap.comp_memLp' (gradient_mem hg d.control d.cont.2)).add
    d.forward

theorem Piece.forwardR (d : Piece hg J s T x p u f h) :
    ∃ v l, Derivatives s T x v l ∧ ∀ᵐ t ∂dt s T,
      HeatSelection.forwardR hg J 0 (x t) (p t) (v t) (l t) = trueForce hg u p f t := by
  obtain ⟨v,l,hv,he⟩ := d.state
  refine ⟨v,l,hv,he.mono fun t ht => ?_⟩
  rw [HeatSelection.forwardR,ht,trueForce,controlGradient,map_add,feedbackMap_apply,zero_smul]
  abel

theorem Piece.backwardR (d : Piece hg J s T x p u f h) :
    ∃ q j, Derivatives s T p q j ∧ ∀ᵐ t ∂dt s T,
      HeatSelection.backwardR J 0 (x t) (p t) (q t) (j t) = h t := by
  obtain ⟨q,j,hq,he⟩ := d.dual
  refine ⟨q,j,hq,he.mono fun t ht => ?_⟩
  rw [HeatSelection.backwardR,ht,neg_zero,zero_smul]
  abel

def residualFactor (g : Geometry) (K : ℝ) :=
  2 * (costFactor g K * (1 + costFactor g K) + 1)

theorem residualFactor_pos (g : Geometry) (hK : 0 ≤ K) : 0 < residualFactor g K := by
  have hh := zero_lt_one.trans_le (factor_ge_one g hK)
  unfold residualFactor
  positivity

theorem Forced.residual {a : U g} (hp : Model P) (hm : rho P = m P)
    (ht : Triple P b a r) (hJ : ‖J.M‖ ≤ K)
    (d : Forced hp.geometry J s T x p u f h) (hd : Small hp.geometry s T B x p u f h) :
    (∫ t, pairSq (trueForce hp.geometry u p f t) (h t) ∂dt s T) ≤
      residualFactor g K * B := by
  obtain ⟨H,hH,hB,hd⟩ := hd
  let C := costFactor g K
  have hc : 0 < C := zero_lt_one.trans_le (factor_ge_one _ ((norm_nonneg _).trans hJ))
  have hi := d.cost_int C
  have hu := (d.gradient hp hm ht hJ).trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae hi (hH.const_mul (1+C)) (hd.mono fun t he => by
      change work _ _ _ _ _ _ + C*pairSq (f t) (h t) ≤ (1+C)*H t
      rw [add_mul,one_mul]
      exact add_le_add he.2 (mul_le_mul_of_nonneg_left he.1 hc.le))) hc.le)
  have hv := norm_sq_integrable (gradient_mem hp.geometry d.control d.cont.2)
  have hw := integral_mono_ae (pair_integrable d.true_mem d.backward)
    ((hv.add hH).const_mul 2) (hd.mono fun t he => by
      simp only [Pi.add_apply,trueForce,pairSq]
      have hi := add_norm_sq (inject hp.geometry (controlGradient hp.geometry u p t)) (f t)
      rw [LinearIsometry.norm_map] at hi
      unfold pairSq at he
      linarith only [hi,he.1,sq_nonneg ‖h t‖])
  rw [integral_const_mul] at hu
  simp only [Pi.add_apply] at hw
  rw [integral_const_mul,integral_add hv hH] at hw
  have he := mul_le_mul_of_nonneg_left hB (residualFactor_pos g ((norm_nonneg _).trans hJ)).le
  refine le_trans ?_ he
  unfold residualFactor
  unfold C at hu
  linarith only [hw,hu]

end Variation

end HeatRigidity
