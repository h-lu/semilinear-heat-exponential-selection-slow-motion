module

public import RigidityProof.RestReaction

/-!
## Affine state motion on the steady set, with no prior manifold structure
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton.Rest
variable {hp : Model P} {A R a : ℝ} {b φ k : H g} {X Y : ℝ → E g}

theorem state_relation (h : Rest hp b a R X Y) (hφ : Switch.inside hp.geometry φ = φ)
    (hd : Dirichlet φ k) (r : ℝ) :
    ⟪φ,(Y r).2⟫_ℝ = ⟪φ,changeReaction P b a (firstPart X r)⟫_ℝ-⟪k,firstPart X r⟫_ℝ := by
  have he := hd.symm_inner (h.graphs r).1
  rw [force_fst hp h.well,neg_sub,inner_sub_right,← (inside_ae hp.geometry).symm,hφ] at he
  unfold firstPart
  rw [h.same r] at he ⊢
  linarith only [he]

theorem static_deriv (h : Rest hp b a R X Y) (hφ : Switch.inside hp.geometry φ = φ)
    (hk : Switch.inside hp.geometry k = k) (hd : Dirichlet φ k) (ha : BoundedBy φ A) (t : ℝ) :
    HasDerivAt (fun r => ⟪φ,(Y r).2⟫_ℝ)
      (⟪φ,Q P (lift P b a (Y t)).1 (error X Y t)⟫_ℝ-⟪k,error X Y t⟫_ℝ) t := by
  have hb (r : ℝ) : BoundedBy (b+a • firstPart X r) R := by
    rw [firstPart,h.same r]
    exact (h.bounded r).1
  have hu := change_deriv hp h.well hb (h.state_deriv t) ha
  have hv := hu.sub (test_deriv (h.state_deriv t) k)
  have hq := potential hp (hb t)
  rw [← inside_commute hp.geometry hq,← (inside_ae hp.geometry).symm,hφ,
    ← (inside_ae hp.geometry).symm k,hk] at hv
  simp_rw [h.state_relation hφ hd]
  have he : (lift P b a (Y t)).1 = b+a • firstPart X t := by
    rw [firstPart,h.same t]; rfl
  rw [he]
  exact hv

theorem velocity (h : Rest hp b a R X Y) (s t : ℝ) :
    Switch.inside hp.geometry (error X Y s) = Switch.inside hp.geometry (error X Y t) := by
  rw [← sub_eq_zero,← map_sub]
  apply inside_zero hp.geometry
  intro f hf
  obtain ⟨k,hk,hi,A,ha⟩ := test_dirichlet hp.geometry hf
  have he : ∀ r, HasDerivAt (fun z => ⟪HeatSelection.field f hf.1.continuous,error X Y z⟫_ℝ)
      0 r := by
    intro r
    simpa only [error,inner_sub_right,sub_self] using!
      (h.adjoint_deriv hk r).sub (h.static_deriv (inside_test hp.geometry hf) hi hk ha r)
  rw [inner_sub_right,const_deriv he s t,sub_self]

theorem affine (h : Rest hp b a R X Y) (t : ℝ) :
    (X t).1 = (X 0).1+t • Switch.inside hp.geometry (error X Y 0) := by
  let v := Switch.inside hp.geometry (error X Y 0)
  have hh (r : ℝ) : HasDerivAt (fun z => firstPart X z-z • v) 0 r := by
    have he := h.state_deriv r
    rw [h.velocity r 0] at he
    simpa only [v,one_smul,sub_self] using! he.sub ((hasDerivAt_id' r).smul_const v)
  have he := const_deriv hh t 0
  rw [zero_smul,sub_zero,sub_eq_iff_eq_add] at he
  exact he

end Hamilton.Rest

end HeatRigidity
