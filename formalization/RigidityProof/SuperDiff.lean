module

public import RigidityProof.Superposition

/-!
## Smooth dependence in operator norm after the Poisson inverse
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Elliptic
variable {f : ℝ → ℝ} {ε : ℝ}

theorem uniform_range (hg : Allowed g) (hf : Continuous f) (x : H g) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : H g), ∀ᵐ ξ ∂dx g, ∀ s ∈ uIcc (poisson hg x ξ) (poisson hg (x+h) ξ),
      |f s - f (poisson hg x ξ)| ≤ ε := by
  let R := smoothing g * ‖x‖ + 1
  obtain ⟨δ,hδ,huni⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  have ht : Tendsto (fun h : H g => smoothing g * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      ((continuous_norm (E := H g)).tendsto 0).const_mul (smoothing g)
  filter_upwards [ht.eventually_lt_const (lt_min hδ one_pos)] with h hh
  filter_upwards [smooth_bound hg x,smooth_bound hg h,
    Lp.coeFn_add (poisson hg x) (poisson hg h)] with ξ hx he ha
  rw [map_add,ha,Pi.add_apply]
  intro s hs
  have hd := Real.dist_le_of_mem_uIcc hs left_mem_uIcc
  rw [Real.dist_eq,Real.dist_eq,sub_add_cancel_left,abs_neg] at hd
  have hm := (hd.trans he).trans_lt hh
  have hi : |s| ≤ R := (show |s| ≤ |s-poisson hg x ξ| + |poisson hg x ξ| by simpa using abs_add_le (s-poisson hg x ξ) (poisson hg x ξ)).trans
    (by unfold R; linarith only [hm.trans_le (min_le_right _ _),hx])
  have hi' : |poisson hg x ξ| ≤ R := hx.trans (le_add_of_nonneg_right zero_le_one)
  simpa only [Real.dist_eq] using (huni s (abs_le.mp hi) _ (abs_le.mp hi')
    (by rw [Real.dist_eq]; exact hm.trans_le (min_le_left _ _))).le

theorem super_cont (hg : Allowed g) (hf : Continuous f) : Continuous (super hg f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.tendsto x).sub_const x
  filter_upwards [ht.eventually (uniform_range hg hf x (half_pos hε))] with y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply op_bound (op_diff (super_spec hg hf y) (super_spec hg hf x)) (half_pos hε).le
  simp only [add_sub_cancel] at hy
  filter_upwards [hy] with ξ hξ using hξ _ right_mem_uIcc

theorem super_deriv (hg : Allowed g) (hf : ContDiff ℝ 1 f) (x : H g) :
    HasFDerivAt (super hg f) (secondSlot hg (super hg (deriv f) x)) x := by
  have hc := hf.continuous_deriv (by norm_num)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hl := smoothing_pos hg
  filter_upwards [uniform_range hg hc x (div_pos hε hl)] with h hh
  apply op_bound (op_diff (op_diff (super_spec hg hf.continuous (x+h))
    (super_spec hg hf.continuous x)) (secondSlot_spec hg hc x h)) (by positivity)
  filter_upwards [hh,smooth_bound hg h,Lp.coeFn_add (poisson hg x) (poisson hg h)]
    with ξ hξ he ha
  let a := poisson hg x ξ
  let b := poisson hg (x+h) ξ
  have hd (s : ℝ) : HasDerivAt (fun t => f t - deriv f a*t) (deriv f s-deriv f a) s := by
    simpa only [mul_one] using! ((hf.differentiable one_ne_zero s).hasDerivAt.sub
      ((hasDerivAt_id' s).const_mul (deriv f a)))
  have hi := (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hξ s hs) left_mem_uIcc right_mem_uIcc
  have hb : b = a + poisson hg h ξ := by unfold a b; rw [map_add,ha,Pi.add_apply]
  rw [show b-a = poisson hg h ξ by rw [hb]; ring,
    show f b - deriv f a*b - (f a - deriv f a*a) =
      f b - f a - deriv f a*poisson hg h ξ by rw [hb]; ring] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left he (div_pos hε hl).le).trans_eq ?_)
  field_simp


set_option synthInstance.maxSize 4096 in
theorem super_smooth (hg : Allowed g) {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (super hg f) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact super_cont hg hf.continuous
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    have hi := ih (hf.deriv' (n := (n : WithTop ℕ∞)))
    have h : ContDiff ℝ n (secondSlot hg) := ContinuousLinearMap.contDiff _
    exact contDiff_succ_iff_hasFDerivAt.mpr
      ⟨fun x => secondSlot hg (super hg (deriv f) x), h.comp hi,
        super_deriv hg (hf.of_le (by simp))⟩

theorem super_two (hg : Allowed g) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (super hg f) := by
  simpa using! super_smooth hg (n := 2) (by simpa using hf)

end Elliptic

end HeatRigidity
