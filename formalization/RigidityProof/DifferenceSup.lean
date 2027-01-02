module

public import RigidityProof.TestConsequences

/-!
## Domination and smoothing for the difference of two actual states

We apply Heat.upper_difference in both orders. The positive majorant
solves the pure heat equation for the magnitude of the input difference.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b : H g} {u v : Input g} {y z w : Path g} {T R M : ℝ}

theorem magnitude_pair (x b : H g) :
    ∀ᵐ ξ ∂dx g, x ξ - b ξ ≤ magnitude (x-b) ξ ∧ b ξ - x ξ ≤ magnitude (x-b) ξ := by
  filter_upwards [magnitude_ae (x-b),Lp.coeFn_sub x b] with ξ hm he
  rw [hm,he,Pi.sub_apply,← neg_sub (x ξ) (b ξ)]
  exact ⟨le_abs_self _,neg_le_abs _⟩

theorem dominated_pair (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b v z)
    (hw : Heat (pureHeat g) T (magnitude (x-b)) (magnitude ∘ (u-v)) w) :
    ∀ᵐ ξ ∂dx g, |(y T - z T) ξ| ≤ w T ξ := by
  have h := hw.linear hp.geometry
  rw [force_abs] at h
  have hpos := h.positive hp.geometry (magnitude_pos _)
    (Eventually.of_forall fun _ => magnitude_pos _)
  have hf (r : ℝ) : force hp.geometry (u-v) r = force hp.geometry u r - force hp.geometry v r :=
    map_sub (inject hp.geometry) _ _
  have h₁ := hy.upper_difference hz hp h hpos ((magnitude_pair x b).mono fun _ e => e.1)
    (Eventually.of_forall fun r => by
      rw [Function.comp_apply,hf]
      exact (magnitude_pair _ _).mono fun _ e => e.1)
  have h₂ := hz.upper_difference hy hp h hpos ((magnitude_pair x b).mono fun _ e => e.2)
    (Eventually.of_forall fun r => by
      rw [Function.comp_apply,hf]
      exact (magnitude_pair _ _).mono fun _ e => e.2)
  filter_upwards [h₁,h₂,Lp.coeFn_sub (y T) (z T)] with ξ he he' hv
  rw [hv,Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith only [he'],he⟩

theorem difference_unit (hp : Model P) (hy : Heat P 1 x u y) (hz : Heat P 1 b v z)
    (hx : ‖x-b‖ ≤ R) (hu : ∀ᵐ r ∂dt 0 1, ‖u r-v r‖ ≤ M) (hm : 0 ≤ M) :
    BoundedBy (y 1-z 1) (smoothSize g R M) := by
  obtain ⟨w,hw,_⟩ := (pure_model hp.geometry).heat_exists zero_le_one (magnitude (x-b))
    (magnitude_input (hy.2.1.sub hz.2.1))
  have h := (hw.linear hp.geometry).unit_upper hp.geometry
    ((magnitude_norm _).le.trans hx) (by simpa only [force,LinearIsometry.norm_map,
      Function.comp_apply,magnitude_norm,Pi.sub_apply]) hm
  exact ((dominated_pair hp hy hz hw).and h).mono fun _ a => a.1.trans a.2

theorem difference_short (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T x v z)
    (ht : T ≤ 1) (hu : ∀ᵐ r ∂dt 0 T, ‖u r-v r‖ ≤ M) (hm : 0 ≤ M) :
    BoundedBy (y T-z T) (smoothSize g 0 M) := by
  obtain ⟨w,hw,_⟩ := (pure_model hp.geometry).heat_exists hy.1 (magnitude (x-x))
    (magnitude_input (hy.2.1.sub hz.2.1))
  have hh : ∀ᵐ ξ ∂dx g, magnitude (x-x) ξ ≤ 0 := by
    filter_upwards [magnitude_ae (x-x),Lp.coeFn_zero ℝ 2 (dx g)] with ξ he he'
    rw [he,sub_self,he',Pi.zero_apply,abs_zero]
  have h := (hw.linear hp.geometry).short_upper hp.geometry ht le_rfl hh
    (by simpa only [force,LinearIsometry.norm_map,Function.comp_apply,magnitude_norm,Pi.sub_apply]) hm
  rw [smoothSize,mul_comm,zero_add]
  rw [zero_add] at h
  exact ((dominated_pair hp hy hz hw).and h).mono fun _ a => a.1.trans a.2

end HeatRigidity
