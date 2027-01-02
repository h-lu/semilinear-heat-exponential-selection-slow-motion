module

public import RigidityProof.PhaseScale

/-!
## Vertical differences of the Hamiltonian field and uniqueness on a stationary fiber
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

variable {R a : ℝ} {b x : H g} {X Y : E g} {hp : Model P}

theorem Q_eq (hp : Model P) (hx : BoundedBy x R) {q : H g} (J : Linearized P x q) :
    Q P x = J.Q := by
  ext1 y
  apply Lp.ext
  filter_upwards [potential hp hx y,J.potential y] with ξ h₁ h₂
  exact h₁.trans h₂.symm

theorem Q_pos (hp : Model P) (hx : BoundedBy x R) (v : H g) : 0 ≤ ⟪v,Q P x v⟫_ℝ := by
  obtain ⟨J⟩ := hx.linearized hp hx
  rw [Q_eq hp hx J]
  exact J.positive hp v

theorem Q_zero (hp : Model P) (hx : BoundedBy x R) {v : H g} (he : Dirichlet v (Q P x v)) :
    v = 0 := by
  by_contra hv
  have hh := mul_pos (gap_pos hp.geometry) (pow_pos (norm_pos_iff.mpr hv) 2)
  linarith only [he.energy hp.geometry, Q_pos hp hx v,hh]

theorem field_vertical (hp : Model P) (h : X.1 = Y.1) :
    field hp X - field hp Y = (inside hp.geometry (X.2-Y.2),Q P X.1 (X.2-Y.2)) := by
  simp only [field,h,Prod.mk_sub_mk,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,map_sub]

theorem force_vertical (hp : Model P) (hb : b ∈ wells P) (h : X.1 = Y.1) (a : ℝ) :
    force hp b a X-force hp b a Y =
      (inside hp.geometry (X.2-Y.2),Q P (lift P b a X).1 (X.2-Y.2)) := by
  by_cases ha : a = 0
  · subst a
    simp only [force,ite_true,V_eq hp hb,frame,blocks_apply,h,Prod.mk_sub_mk,map_sub,
      sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,lift,zero_smul,add_zero,label]
    rw [Q_eq hp (well_bound hp hb) (jet hp b hb)]
  have he : (lift P b a X).1 = (lift P b a Y).1 := by simp only [lift,Prod.fst_add,Prod.smul_fst,h]
  rw [force,force,ite_eq_right ha,ite_eq_right ha,← smul_sub,sub_sub_sub_cancel_right,
    field_vertical hp he]
  have hh : (lift P b a X).2-(lift P b a Y).2 = a • (X.2-Y.2) := by
    simp only [lift,Prod.snd_add,Prod.smul_snd,add_sub_add_left_eq_sub,smul_sub]
  rw [hh,map_smul,map_smul,Prod.smul_mk,inv_smul_smul₀ ha,inv_smul_smul₀ ha]

theorem vertical_unique (hb : b ∈ wells P) (h : X.1 = Y.1) (hx : BoundedBy (lift P b a X).1 R)
    (hu : Graph 0 X (-force hp b a X)) (hv : Graph 0 Y (-force hp b a Y)) :
    X = Y := by
  have he := hu.sub hv
  rw [← neg_sub',force_vertical hp hb h] at he
  have hi := (graph_zero.mp he).2
  simp only [Prod.snd_neg,neg_neg,Prod.snd_sub] at hi
  exact Prod.ext h (sub_eq_zero.mp (Q_zero hp hx hi))

end Hamilton

end HeatRigidity
