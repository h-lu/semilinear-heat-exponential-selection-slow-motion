module

public import RigidityProof.InitialTrace

/-!
## Multiplying a forced piece by a scalar time cutoff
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

def mult {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ → ℝ) (x : ℝ → E) := fun t => c t • x t

theorem mult_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {z : ℝ → E} (hc : Continuous c) (hz : MemLp z 2 (dt s T)) :
    MemLp (mult c z) 2 (dt s T) := (dt_memLp hc.continuousOn ∞).smul hz

theorem Piece.mul {c d : ℝ → ℝ} (a : Piece hg J s T x p u f h)
    (hd : Continuous d) (hc : ∀ t, HasDerivAt c (d t) t) :
    Piece hg J s T (mult c x) (mult c p) (mult c u)
      (mult d x + mult c f) (-mult d p + mult c h) := by
  have hu := continuous_iff_continuousAt.mpr (fun t => (hc t).continuousAt)
  refine ⟨a.order,mult_mem hu a.control,
    (mult_mem hd (dt_memLp a.cont.1 2)).add (mult_mem hu a.forward),
    (mult_mem hd (dt_memLp a.cont.2 2)).neg.add (mult_mem hu a.backward),?_,?_⟩
  · obtain ⟨v,l,hv,he⟩ := a.state
    refine ⟨_,_,hv.mul a.order hd hc,he.mono fun t ht => ?_⟩
    simp only [mult,Pi.add_apply,map_smul]
    have hi := congrArg (fun z => c t • z) ht
    simp only [smul_sub,smul_add] at hi
    rw [add_sub_assoc,add_assoc,hi]
    abel
  obtain ⟨q,j,hq,he⟩ := a.dual
  refine ⟨_,_,hq.mul a.order hd hc,he.mono fun t ht => ?_⟩
  simp only [mult,Pi.add_apply,Pi.neg_apply,map_smul]
  have hi := congrArg (fun z => c t • z) ht
  simp only [smul_sub,smul_add,smul_neg] at hi
  rw [neg_add,add_sub_assoc,add_assoc,hi,add_assoc]

theorem work_zero (hg : Allowed g) (x p f h : H g) (c d : ℝ) :
    work hg (c • (-cut (du_le_dx hg) p)) (c • x) (c • p)
      (d • x+c • f) (-(d • p)+c • h) = -c^2 * (⟪f,p⟫_ℝ + ⟪x,h⟫_ℝ) := by
  have hm : mismatch hg (c • (-cut (du_le_dx hg) p)) (c • p) = 0 := by
    rw [mismatch,map_smul,smul_neg,neg_add_cancel]
  rw [work,hm,inner_zero_right]
  simp only [inner_add_left,inner_add_right,inner_neg_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

end Variation

end HeatRigidity
