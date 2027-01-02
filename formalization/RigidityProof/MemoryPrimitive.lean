module

public import RigidityProof.DepthRate

/-!
## Absolute continuity of the backward memory and moving-interval integrals
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {T S s t h : ℝ} {y : Path g} {u : Input g}
  {f : ℝ → ℝ}

def graphFlux (P : Problem g) (y : Path g) (u : Input g) (r : ℝ) :=
  pairDistSq P (y r) (u r)

theorem reflected_integral (f : ℝ → ℝ) (T h : ℝ) :
    (∫ r, f (T-r) ∂dt 0 h) = ∫ r, f r ∂dt (T-h) T := by
  simpa using (backwards_dt T 0 h).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding f

theorem memory_factor (P : Problem g) (y : Path g) (u : Input g) (T h : ℝ) :
    memory P y u (T-h) T = Real.exp (-(μ₀ g)*h) *
      (1 + ∫ r, Real.exp (μ₀ g*r) * graphFlux P y u (T-r) ∂dt 0 h) := by
  rw [memory,sub_sub_cancel,← reflected_integral,mul_add,mul_one,neg_mul,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  rw [← mul_assoc,← Real.exp_add,show -(μ₀ g*h)+μ₀ g*r = -(μ₀ g*(T-r-(T-h))) by ring]
  rfl

theorem memory_primitive (hs : 0 ≤ S) (hf : Integrable (graphFlux P y u) (dt (T-S) T)) :
    Primitive 0 S (fun r => memory P y u (T-r) T)
      (fun r => graphFlux P y u (T-r)-μ₀ g*memory P y u (T-r) T) := by
  have hi : Integrable (fun r => graphFlux P y u (T-r)) (dt 0 S) :=
    (backwards_dt T 0 S).integrable_comp_of_integrable
      (show Integrable (graphFlux P y u) (dt (T-S) (T-0)) by simpa using hf)
  have hh := (Cubic.exp_weight 0 S (-(μ₀ g)) hs).prod
    (Primitive.integral (weighted_integrable (μ₀ g) hi) 1) hs
  simp_rw [memory_factor]
  apply hh.congr
  filter_upwards with r
  rw [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  ring

theorem right_dissipation (hp : Model P) (hy : Segment P u y s T) (hs : s ≤ T-S) :
    Primitive 0 S (fun r => dissipation P y u s (T-r))
      (fun r => -graphFlux P y u (T-r)) := by
  have hi : Integrable (graphFlux P y u) (dt (T-S) (T-0)) := by
    rw [sub_zero]
    exact (hy.integrable hp).mono_measure (dt_mono hs le_rfl)
  refine ⟨((backwards_dt T 0 S).integrable_comp_of_integrable hi).neg,fun r hr => ?_⟩
  dsimp only
  rw [sub_zero,integral_neg,reflected_integral]
  have hh := hy.add hp (l := T-r)
    ⟨hs.trans (sub_le_sub_left hr.2 _),sub_le_self _ hr.1⟩
  exact eq_sub_of_add_eq hh |>.trans (sub_eq_add_neg _ _)

theorem central_dissipation (hp : Model P) (hy : Segment P u y s T) (hs : s+S ≤ T-S) :
    Primitive 0 S (fun r => dissipation P y u (s+r) (T-r))
      (fun r => -(graphFlux P y u (s+r) + graphFlux P y u (T-r))) := by
  by_cases h : 0 ≤ S
  · have hh := (right_dissipation hp hy (by linarith : s ≤ T-S))
    have hi : Primitive 0 S (fun r => dissipation P y u s (s+r))
        (fun r => graphFlux P y u (s+r)) := by
      have hd : Primitive s T (fun r => dissipation P y u s r) (graphFlux P y u) :=
        ⟨hy.integrable hp,fun _ _ => by simp [dissipation,dt_same,graphFlux]⟩
      exact Primitive.offset (a := s) (s := 0) (t := S) (w := fun r => dissipation P y u s r) (z := graphFlux P y u) (by rw [add_zero]; exact hd.restrict le_rfl (by linarith))
    have hw := (hh.sub hi).congr (U := fun r =>
      -(graphFlux P y u (s+r) + graphFlux P y u (T-r))) (by
        filter_upwards with r
        simp only [Pi.sub_apply]; ring)
    refine ⟨hw.1,fun r hr => ?_⟩
    have he := hw.2 r hr
    simp only [Pi.sub_apply,add_zero,sub_zero] at he ⊢
    have ha := (hy.part hp.geometry le_rfl (by linarith [hr.2]) (sub_le_self T hr.1)).add hp
      (l := s+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩
    rw [show dissipation P y u s s = 0 by simp [dissipation,dt_same]] at he
    linarith only [he,ha]
  · have he : Icc 0 S = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge h)
    simp [Primitive,dt,he]

end HeatRigidity
