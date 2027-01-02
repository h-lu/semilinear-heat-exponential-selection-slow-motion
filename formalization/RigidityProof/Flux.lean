module

public import RigidityProof.GaussianWall

/-!
## Boundary sign for pairing positive Dirichlet states against Gaussians

Subtract the exponential of a tilted quadratic to kill the trace. Its
Laplacian is nonnegative. Only its pairing against the given Laplacian
has to vanish in the limit.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Gaussian
variable {y h : H g} {z : Space g} {a k : ℝ}

theorem wall_factor (z : Space g) (a k : ℝ) :
    ∃ f : Space g → ℝ, ContDiff ℝ ∞ f ∧
      bell z a - Real.exp ∘ tilt z a k = wall g * f := by
  let F : ℝ → ℝ := fun r => 1 - Real.exp (-k*r)
  have hF : ContDiff ℝ ∞ (dslope F 0) := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    have ha : AnalyticAt ℝ F r := by unfold F; fun_prop
    exact (ha.dslope 0).contDiffAt
  refine ⟨bell z a * (dslope F 0 ∘ wall g),(bell_smooth _ _).mul
    (hF.comp (wall_smooth _)),?_⟩
  funext x
  have he := sub_smul_dslope F 0 (wall g x)
  rw [sub_zero,smul_eq_mul,show F 0 = 0 by simp [F],sub_zero] at he
  simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply,tilt,Pi.smul_apply,smul_eq_mul,
    Real.exp_sub,bell]
  rw [show wall g x * (_ * dslope F 0 (wall g x)) = _ * (wall g x * dslope F 0 (wall g x))
      from mul_left_comm _ _ _,he,show F (wall g x) = 1 - Real.exp (-k*wall g x) from rfl,neg_mul k,Real.exp_neg]
  ring

theorem lap_minus {f q : Space g → ℝ} (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q) :
    HeatSelection.lap (f-q) = HeatSelection.lap f - HeatSelection.lap q := by
  unfold HeatSelection.lap
  simp_rw [partial_sub hf hq,partial_sub (smooth_partial hf _) (smooth_partial hq _),
    Finset.sum_sub_distrib]

def expTilt (z : Space g) (a k : ℝ) := Real.exp ∘ tilt z a k

theorem tilt_exp_smooth (z : Space g) (a k : ℝ) : ContDiff ℝ ∞ (expTilt z a k) :=
  (tilt_smooth _ _ _).exp

theorem flux_approx (hg : Allowed g) (hy : Dirichlet y h) (hp : Positive y)
    (z : Space g) (hk : a ≤ k) :
    ⟪h,field (bell z a) (bell_smooth z a).continuous⟫_ℝ -
      ⟪h,field (expTilt z a k) (tilt_exp_smooth z a k).continuous⟫_ℝ ≤
    ⟪y,field (HeatSelection.lap (bell z a)) (lap_smooth (bell_smooth z a)).continuous⟫_ℝ := by
  obtain ⟨f,hf,he⟩ := wall_factor z a k
  have hc := bell_smooth z a
  have hd := tilt_exp_smooth z a k
  have hs : Dirichlet (field (bell z a-expTilt z a k) (hc.sub hd).continuous)
      (field (HeatSelection.lap (bell z a-expTilt z a k))
        (lap_smooth (hc.sub hd)).continuous) := by
    change bell z a - expTilt z a k = _ at he
    have h₁ := hc.sub hd
    have hl : ∀ (q : Space g → ℝ) (hq : ContDiff ℝ ∞ q), q = wall g * f →
        Dirichlet (field q hq.continuous) (field (HeatSelection.lap q) (lap_smooth hq).continuous) := by
      rintro _ _ rfl
      exact wall_dirichlet hg hf
    exact hl _ h₁ he
  have hv : 0 ≤ ⟪y,field (HeatSelection.lap (expTilt z a k)) (lap_smooth hd).continuous⟫_ℝ := by
    rw [real_inner_comm,field_inner]
    apply integral_nonneg_of_ae
    filter_upwards [hp] with x hx
    exact mul_nonneg (tilt_lap_nonneg z hk x) hx
  have hj := hy.symm_inner hs
  rw [field_sub hc.continuous hd.continuous,inner_sub_right] at hj
  have heq : field (HeatSelection.lap (bell z a-expTilt z a k)) (lap_smooth (hc.sub hd)).continuous =
      field (HeatSelection.lap (bell z a)) (lap_smooth hc).continuous -
        field (HeatSelection.lap (expTilt z a k)) (lap_smooth hd).continuous := by
    rw [← field_sub]
    congr 1
    exact lap_minus hc hd
  rw [heq,inner_sub_right] at hj
  exact hj.ge.trans (sub_le_self _ hv)

theorem tilt_vanish (hg : Allowed g) (h : H g) (z : Space g) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => ⟪h,field (expTilt z a n) (tilt_exp_smooth z a n).continuous⟫_ℝ)
      atTop (𝓝 0) := by
  simp_rw [real_inner_comm _ h,field_inner,smul_eq_mul]
  rw [← integral_zero (μ := dx g) (G := ℝ)]
  have hm := (Lp.memLp h).integrable (by norm_num)
  apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
    (fun n => (tilt_exp_smooth z a n).continuous.aestronglyMeasurable.mul
      hm.aestronglyMeasurable) hm.norm
  · intro n
    filter_upwards [dx_ae g] with x hx
    rw [Pi.mul_apply,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simp only [expTilt,Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff,tilt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (sq_nonneg _)).trans (mul_nonneg (Nat.cast_nonneg _) ((wall_pos hg).mpr hx).le))
  filter_upwards [dx_ae g] with x hx
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const ((wall_pos hg).mpr hx)
  have he := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _
    (((-a) • sqShift z) x) (tendsto_neg_atTop_atBot.comp ht))
  have hl := he.mul_const (h x)
  rw [zero_mul] at hl
  exact hl

theorem flux (hg : Allowed g) (hy : Dirichlet y h) (hp : Positive y) (z : Space g)
    (ha : 0 ≤ a) :
    ⟪h,field (bell z a) (bell_smooth z a).continuous⟫_ℝ ≤
    ⟪y,field (HeatSelection.lap (bell z a)) (lap_smooth (bell_smooth z a)).continuous⟫_ℝ := by
  have ht := (tilt_vanish hg h z ha).const_sub
    ⟪h,field (bell z a) (bell_smooth z a).continuous⟫_ℝ
  rw [sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with n hn
  exact flux_approx hg hy hp z hn

end Gaussian

end HeatRigidity
