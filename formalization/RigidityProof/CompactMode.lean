module

public import RigidityProof.RestCostate

/-!
## From a nonzero line velocity to a compactly supported elliptic pair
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

variable {hp : Model P} {a R L : ℝ} {b r v z : H g} {X Y : ℝ → E g}

/-- The two compactly supported members of the velocity calculation in Section 4.
The signed adjoint here is the negative of the paper's r. -/
structure CompactMode (hp : Model P) (b v r : H g) : Prop where
  well : b ∈ wells P
  state : Dirichlet v (Q P b v-r)
  dual : Dirichlet r (Q P b r + (coeff hp b).2 v)
  actV : Switch.inside hp.geometry v = v
  actR : Switch.inside hp.geometry r = r

theorem support (hp : Model P) (hb : b ∈ wells P) (hv : v = Switch.inside hp.geometry z)
    (hz : Dirichlet z (Q P b z-r))
    (hs : Dirichlet v (Q P b v-Switch.inside hp.geometry r))
    (hq : Dirichlet r (Q P b r+(coeff hp b).2 v)) :
    CompactMode hp b v r := by
  let D := Switch.inside hp.geometry
  let M := (coeff hp b).2
  let J := jet hp b hb
  have hm : D (M v) = M v := by
    have he : M = J.M := by unfold M coeff;rw [dite_eq_left hb]
    rw [he,hv,inside_commute hp.geometry J.weight,inside_twice]
  have h₁ : Dirichlet (v-z) (J.Q (v-z)-(D r-r)) := by
    rw [← Q_eq hp (well_bound hp hb) J,map_sub,sub_sub_sub_comm]
    exact hs.sub hz
  have h₂ : Dirichlet r (J.Q r-(-M v)) := by
    rw [← Q_eq hp (well_bound hp hb) J,sub_neg_eq_add]; exact hq
  have he := J.green h₁ h₂
  have hz₁ : ⟪v-z,-M v⟫_ℝ = 0 := by
    rw [inner_neg_right,inner_sub_left,show ⟪v,M v⟫_ℝ = ⟪z,M v⟫_ℝ from
      (congrArg (fun w => ⟪w,M v⟫_ℝ) hv).trans (((inside_ae hp.geometry).symm z (M v)).trans
        (congrArg (fun w => ⟪z,w⟫_ℝ) hm)),sub_self,neg_zero]
  have hd : D (D r-r) = 0 := by rw [map_sub,show D (D r) = D r from inside_twice _ _,sub_self]
  have hh : ⟪D r-r,D r⟫_ℝ = 0 := by
    rw [← (inside_ae hp.geometry).symm (D r-r),hd,inner_zero_left]
  have hi : D r = r := by
    have hj : ‖D r-r‖^2 = 0 := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_right,hh,← he,hz₁,sub_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))
  rw [show Switch.inside hp.geometry r = r from hi] at hs
  exact ⟨hb,hs,hq,by rw [hv,inside_twice],hi⟩

theorem Rest.mode (h : Rest hp b a R X Y) (hy : (X 0).1 = 0)
    (hl : ∀ t : ℝ, ‖X t‖ ≤ L*(1+|t|)) (hn : 1 ≤ ‖X 0‖) :
    ∃ v r, CompactMode hp b v r ∧ r ≠ 0 := by
  let v := Switch.inside hp.geometry (Rest.error X Y 0)
  have hu (t : ℝ) : (X t).1 = t • v := by rw [h.affine,hy,zero_add]
  obtain ⟨r,hr⟩ := h.dual_linear hu
  let J := jet hp b h.well
  obtain ⟨F,hF⟩ := J.inverse_exists hp (well_bound hp h.well)
  have hz := hF r
  rw [← Q_eq hp (well_bound hp h.well) J] at hz
  have he := h.linear_costate hu hr hz hl
  have h₁ : v = Switch.inside hp.geometry (F r) := by
    unfold v Rest.error
    rw [hr,zero_smul,sub_zero,he]
  have h₂ : r ≠ 0 := by
    intro hh
    rw [hh,map_zero] at he
    have hx : X 0 = 0 := Prod.ext hy he
    rw [hx,norm_zero] at hn
    linarith
  have ha : a = 0 := by
    by_contra hh
    have hv := h.no_motion hh hu
    have hi : (Y 1).1 = (0:E g).1 := by rw [← h.same,hu,hv,smul_zero];rfl
    have hg : Graph 0 (0:E g) (-force hp b a 0) := by
      rw [Rest.force_zero,neg_zero,graph_iff hp.geometry];simp
    have hy' := vertical_unique h.well hi (h.bounded 1).1 (h.fixed 1) hg
    have hr' := hr 1
    rw [hy',Prod.snd_zero,one_smul] at hr'
    exact h₂ hr'.symm
  subst a
  have hg := h.graphs 1
  have hi : (Y 1).1 = v := by rw [← h.same,hu,one_smul]
  simp only [force,ite_true,V,blocks_apply,hu,hr,hi,one_smul,neg_sub] at hg
  have hc : (coeff hp b).1 = Q P b := by
    rw [Q_eq hp (well_bound hp h.well) J,coeff,dite_eq_left h.well]
  rw [hc,add_comm] at hg
  exact ⟨v,r,support hp h.well h₁ hz hg.1 hg.2,h₂⟩

end Hamilton

end HeatRigidity
