module

public import RigidityProof.RightCut

/-!
## A decaying extension of a strong adjoint trace to negative time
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

variable {L R : ℝ}

theorem solve_trace (hp : Model P) (J : Linearized P b r) (hb : b ∈ wells P)
    (hd : Derivatives 0 L p q j) (hL : 0 ≤ L) :
    ∃ X V H : Path g, X 0 = p 0 ∧ Derivatives 0 L X V H ∧
      ∀ᵐ t ∂dt 0 L, V t-H t+J.Q (X t) = 0 := by
  obtain ⟨k,D,hD⟩ := J.potential_eq hp (well_bound hp hb)
  have hi := J.Q.comp_memLp' (dt_memLp (hd.primitive.continuous hL) 2)
  obtain ⟨z,v,l,hz,hv,he,_⟩ := D.solve hp.geometry hL (continuousOn_const (c := b))
    ((hd.1.sub hd.2.1).add hi)
  refine ⟨_,_,_,by rw [Pi.sub_apply,hz,sub_zero],hd.sub hv,he.mono fun t ht => ?_⟩
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,← hD] at ht
  simp only [Pi.sub_apply,map_sub]
  rw [sub_sub_sub_comm,← add_sub_add_comm]
  exact sub_eq_zero.mpr ht.symm

theorem past_solution (hp : Model P) (J : Linearized P b r) (hb : b ∈ wells P)
    (hd : Derivatives 0 R p q j) (hL : 0 ≤ L) (hR : L ≤ R) :
    ∃ z v l : Path g, z 0 = p 0 ∧ Derivatives (-L) 0 z v l ∧
      ∀ᵐ t ∂dt (-L) 0, -v t - l t + J.Q (z t) = 0 := by
  obtain ⟨y,v,l,hy,hd',he⟩ := solve_trace hp J hb (hd.restrict le_rfl hR) hL
  have hv : Derivatives (-L) 0 (backwards 0 y) (-backwards 0 v) (backwards 0 l) :=
    Derivatives.reverse (by simpa using hd')
  refine ⟨_,_,_,by simpa [backwards] using hy,hv,?_⟩
  have hh : ∀ᵐ t ∂dt (0-0) (0- -L), v t-l t+J.Q (y t) = 0 := by simpa using he
  filter_upwards [(backwards_dt 0 (-L) 0).quasiMeasurePreserving.ae hh] with t ht
  simpa only [Pi.neg_apply,neg_neg,backwards] using ht

theorem past_decay (hp : Model P) (hd : Derivatives (-L) 0 p q j)
    (he : ∀ᵐ t ∂dt (-L) 0, -q t-j t+J.Q (p t) = 0)
    {t : ℝ} (ht : t ∈ Icc (-L) 0) :
    ‖p t‖ ≤ Real.exp (-(gap g/2)*(-t))*‖p 0‖ := by
  have hi := Primitive.reverse_decay (M := 0) ht.2 hp.geometry
    (hd.primitive.restrict ht.1 le_rfl) (by
      filter_upwards [ae_mono (dt_mono ht.1 le_rfl) he,
        ae_mono (dt_mono ht.1 le_rfl) hd.2.2.2] with a ha hj
      have hh := congrArg (inner ℝ (p a)) ha
      simp only [inner_add_right,inner_sub_right,inner_zero_right] at hh
      linarith only [hj.energy hp.geometry,J.positive hp (p a),hh])
  simp only [zero_sub,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,show -(gap g/2)*(-t) + -(gap g/2)*(-t) =
    -gap g*(-t) by ring]
  exact hi

theorem past_piece (hp : Model P) (J : Linearized P b r) (hb : b ∈ wells P)
    (hd : Derivatives 0 R p q j) (hL : 0 ≤ L) (hR : L ≤ R) :
    ∃ z, z 0 = p 0 ∧ Piece hp.geometry J (-L) 0 0 z 0 0 0 ∧
      ∀ t ∈ Icc (-L) 0, ‖z t‖ ≤ Real.exp (-(gap g/2)*(-t))*‖p 0‖ := by
  obtain ⟨z,v,l,hz,hv,he⟩ := past_solution hp J hb hd hL hR
  refine ⟨z,hz,⟨neg_nonpos.mpr hL,MemLp.zero,MemLp.zero,MemLp.zero,?_,
    ⟨v,l,hv,by simpa using he⟩⟩,fun t ht => ?_⟩
  · exact ⟨0,0,by simp [Derivatives,MemLp.zero,Dirichlet.zero]⟩
  rw [← hz]
  exact past_decay hp hv he ht

end Variation

end HeatRigidity
