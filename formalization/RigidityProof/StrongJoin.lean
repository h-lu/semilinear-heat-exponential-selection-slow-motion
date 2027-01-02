module

public import RigidityProof.GradientBound

/-!
## Gluing strong Dirichlet paths across zero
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

section
variable {E : Type} {a b : ℝ → E}
theorem left_zero (r : ℝ) (hr : r ≤ 0) : joinAt 0 a b r = a r := ite_eq_left hr
theorem right_zero (he : a 0 = b 0) (ht : 0 ≤ T) :
    EqOn (joinAt 0 a b) b (Icc 0 T) := by
  simpa only [show offset 0 (joinAt 0 a b) = joinAt 0 a b by ext t; simp [offset]] using join_right he ht
theorem left_ae : joinAt 0 a b =ᵐ[dt s 0] a :=
  (dt_ae_closed s 0).mono fun r hr => left_zero r hr.2
theorem right_ae : joinAt 0 a b =ᵐ[dt 0 T] b := by
  simpa only [show offset 0 (joinAt 0 a b) = joinAt 0 a b by ext t; simp [offset]] using (join_right_ae (a := 0) (b := T) (v := a) (w := b))

theorem mem_join [NormedAddCommGroup E] (hs : s ≤ 0) (ht : 0 ≤ T)
    (ha : MemLp a 2 (dt s 0)) (hb : MemLp b 2 (dt 0 T)) :
    MemLp (joinAt 0 a b) 2 (dt s T) := by
  rw [← dt_add hs ht]
  exact (ha.ae_eq left_ae.symm).add_measure (hb.ae_eq right_ae.symm)
end

theorem join_deriv (hs : s ≤ 0) (ht : 0 ≤ T) (he : x 0 = p 0)
    (ha : Derivatives s 0 x v l) (hb : Derivatives 0 T p q j) :
    Derivatives s T (joinAt 0 x p) (joinAt 0 v q) (joinAt 0 l j) := by
  have hv := mem_join hs ht ha.1 hb.1
  refine ⟨hv,mem_join hs ht ha.2.1 hb.2.1,fun t hr => ?_,?_⟩
  · rw [left_zero _ hs]
    rcases le_total t 0 with h|h
    · have hi : joinAt 0 v q =ᵐ[dt s t] v := ae_mono (dt_mono le_rfl h) left_ae
      rw [left_zero t h,integral_congr_ae hi,ha.2.2.1 t ⟨hr.1,h⟩]
    rw [right_zero he ht (show t ∈ Icc 0 T from ⟨h,hr.2⟩),
      ← dt_integral_add hs h ((hv.integrable (by norm_num)).mono_measure (dt_mono le_rfl hr.2)),
      integral_congr_ae (left_ae (a := v) (b := q)),integral_congr_ae (right_ae (a := v) (b := q)),
      ← add_assoc,← ha.2.2.1 0 (right_mem_Icc.mpr hs),he]
    exact hb.2.2.1 t ⟨h,hr.2⟩
  rw [← dt_add hs ht,ae_add_measure_iff]
  constructor
  · filter_upwards [ha.2.2.2,left_ae (a := x) (b := p),left_ae (a := l) (b := j)]
      with t hd hx hl
    rwa [hx,hl]
  filter_upwards [hb.2.2.2,right_ae (a := x) (b := p),right_ae (a := l) (b := j)]
    with t hd hx hl
  rwa [hx,hl]

end Variation

end HeatRigidity
