module

public import RigidityProof.RestLine
public import RigidityProof.Actuation

/-!
## Dynamics on the steady set tested against the Dirichlet domain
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

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {s t r : ℝ} {x v : ℝ → E'}

theorem primitive_deriv (hc : Continuous v) (h : Primitive s t x v) (hr : r ∈ Ioo s t) :
    HasDerivAt x (v r) r := by
  apply ((primitive_point hc s r).const_add (x s)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
  exact (h.2 y (Ioo_subset_Icc_self hy)).trans (congrArg (x s + ·) (dt_integral hy.1.le v))

omit [CompleteSpace E'] in
theorem const_deriv {x : ℝ → E'} (h : ∀ t, HasDerivAt x 0 t) (s t : ℝ) : x s = x t :=
  is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) _ _

theorem primitive_test {x v : Path g} (h : Primitive s t x v) (φ : H g) :
    Primitive s t (fun r => ⟪φ,x r⟫_ℝ) (fun r => ⟪φ,v r⟫_ℝ) := by
  refine ⟨(innerSL ℝ φ).integrable_comp h.1,?_⟩
  intro r hr
  dsimp only
  rw [h.2 r hr,inner_add_right,integral_inner (h.1.mono_measure (dt_mono le_rfl hr.2))]

namespace Rest

variable {hp : Model P} {b φ k : H g} {a R : ℝ} {X Y : ℝ → E g}

def error (X Y : ℝ → E g) (t : ℝ) : H g := (X t).2-(Y t).2

theorem error_cont (h : Rest hp b a R X Y) : Continuous (error X Y) :=
  (continuousOn_univ.mp h.arc.cont).snd.sub h.cont.snd

theorem vertical (h : Rest hp b a R X Y) (t : ℝ) :
    force hp b a (X t)-force hp b a (Y t) =
      (Switch.inside hp.geometry (error X Y t),
        Q P (lift P b a (Y t)).1 (error X Y t)) := by
  rw [force_vertical hp h.well (h.same t)]
  simp only [lift,Prod.fst_add,Prod.smul_fst,h.same,error]

theorem potential_cont (h : Rest hp b a R X Y) :
    Continuous (fun t => Q P (lift P b a (Y t)).1 (error X Y t)) := by
  have hc := (continuousOn_univ.mp h.arc.force).sub (continuousOn_univ.mp
    (force_cont hp h.cont.continuousOn (fun t _ => h.bounded t)))
  have he : (fun t => Q P (lift P b a (Y t)).1 (error X Y t)) =
      fun t => (force hp b a (X t)-force hp b a (Y t)).2 := by
    funext t
    rw [h.vertical]
  rw [he]
  exact hc.snd

theorem graphs (h : Rest hp b a R X Y) (t : ℝ) :
    Dirichlet (X t).1 (-(force hp b a (Y t)).1) ∧
    Dirichlet (Y t).2 (force hp b a (Y t)).2 := by
  rw [h.same]
  simpa only [Prod.fst_neg,Prod.snd_neg,neg_neg] using graph_zero.mp (h.fixed t)

theorem state (h : Rest hp b a R X Y) (hr : s < t) :
    Primitive s t (firstPart X) (Switch.inside hp.geometry ∘ error X Y) := by
  obtain ⟨v,l,hv,he⟩ := h.arc.strong_left hp.geometry (subset_univ _)
    (sub_lt_self s zero_lt_one) hr
  apply hv.primitive.congr
  filter_upwards [hv.2.2.2,he] with w hw he
  have hl := hw.unique (h.graphs w).1
  have hd := congrArg Prod.fst (h.vertical w)
  simp only [total,zero_apply,zero_add,Function.comp_apply] at he
  simp only [Prod.fst_sub] at hd
  rw [he,hl,neg_add_eq_sub,hd]
  rfl

theorem state_deriv (h : Rest hp b a R X Y) (t : ℝ) :
    HasDerivAt (firstPart X) (Switch.inside hp.geometry (error X Y t)) t :=
  primitive_deriv ((Switch.inside hp.geometry).continuous.comp h.error_cont)
    (h.state (show t-1 < t+1 by linarith)) ⟨by linarith,by linarith⟩

theorem paired (h : Rest hp b a R X Y) (hd : Dirichlet φ k) (hr : s < t) :
    Primitive s t (fun r => ⟪φ,(X r).2⟫_ℝ) (fun r =>
      ⟪φ,Q P (lift P b a (Y r)).1 (error X Y r)⟫_ℝ-⟪k,error X Y r⟫_ℝ) := by
  obtain ⟨q,j,hq,he⟩ := h.arc.strong_right hp.geometry (subset_univ _) hr (lt_add_one t)
  apply (primitive_test hq.primitive φ).congr
  filter_upwards [hq.2.2.2,he] with w hw he
  have hj := hd.symm_inner (hw.sub (h.graphs w).2)
  have hv := congrArg Prod.snd (h.vertical w)
  simp only [total,zero_apply,zero_add,Function.comp_apply] at he
  simp only [Prod.snd_sub] at hv
  change ⟪φ,q w⟫_ℝ = _
  rw [he,← hv,show error X Y w = lastPart X w-(Y w).2 from rfl,← hj,
    inner_sub_right,inner_sub_right,inner_sub_right]
  ring

theorem adjoint_deriv (h : Rest hp b a R X Y) (hd : Dirichlet φ k) (t : ℝ) :
    HasDerivAt (fun r => ⟪φ,(X r).2⟫_ℝ)
      (⟪φ,Q P (lift P b a (Y t)).1 (error X Y t)⟫_ℝ-⟪k,error X Y t⟫_ℝ) t :=
  primitive_deriv ((continuous_const.inner h.potential_cont).sub
    (continuous_const.inner h.error_cont)) (h.paired hd (show t-1 < t+1 by linarith))
    ⟨by linarith,by linarith⟩

end Rest
end Hamilton

end HeatRigidity
