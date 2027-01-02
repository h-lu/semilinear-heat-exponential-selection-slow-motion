module

public import RigidityProof.ForcedModes

/-!
## Integrated gradient estimate with homogeneous endpoints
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

def forcingCost (hg : Allowed g) (C : ℝ) (u : U g) (x p f h : H g) :=
  work hg u x p f h + C*pairSq f h

theorem Forced.cost_int (d : Forced hg J s T x p u f h) (C : ℝ) :
    Integrable (fun t => forcingCost hg C (u t) (x t) (p t) (f t) (h t)) (dt s T) :=
  (((dt_inner_integrable d.control (gradient_mem hg d.control d.cont.2)).sub
    (dt_inner_integrable d.forward (dt_memLp d.cont.2 2))).sub
    (dt_inner_integrable (dt_memLp d.cont.1 2) d.backward)).add
    ((pair_integrable d.forward d.backward).const_mul C)

theorem Forced.gradient {a : U g} (hp : Model P) (hm : rho P = m P)
    (ht : Triple P b a r) (hJ : ‖J.M‖ ≤ K)
    (d : Forced hp.geometry J s T x p u f h) :
    (∫ t, ‖controlGradient hp.geometry u p t‖^2 ∂dt s T) ≤
      costFactor g K * ∫ t, forcingCost hp.geometry (costFactor g K)
        (u t) (x t) (p t) (f t) (h t) ∂dt s T := by
  have hv := gradient_mem hp.geometry d.control d.cont.2
  have hx := dt_memLp d.cont.1 2
  have hq := dt_memLp d.cont.2 2
  have hu := ((matched_cross d.control hv).sub (matched_cross d.forward hq)).sub
    (matched_cross hx d.backward)
  have hc := (hu.add (((matched_band d.forward).add
    (matched_band d.backward)).mul (costFactor g K))).mul (costFactor g K)
  rw [← integral_const_mul]
  refine (matched_band hv).le hc (fun η => ?_)
  obtain ⟨ha,hb⟩ := d.harmonic (2*Real.pi*η)
  have he := mode_defect hp hm ht hJ ha hb
  simp only [work,pairSq] at he
  simp only [cross,band,gradient_moment hp.geometry (cw_cont _) d.control hq,
    gradient_moment hp.geometry (sw_cont _) d.control hq]
  exact he.trans_eq (by ring)

end Variation

end HeatRigidity
