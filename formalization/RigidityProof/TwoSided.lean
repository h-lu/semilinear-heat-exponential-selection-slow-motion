module

public import RigidityProof.WindowRecovery
public import RigidityProof.Corollary105

/-!
## The two-sided observation precludes every open slow set
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {K R t r : ℝ} {x : H g} {T : ℕ → ℝ} {u : ℕ → Input g} {y : ℕ → Path g}
  {k : ℕ} {φ : H g → ℝ} {Γ : Path g}

theorem complete_windows {z : Path g}
    (h : ∀ l : ℕ, (l:ℝ)+1 ≤ r →
      window P z l ≤ K*(1/(1+(l:ℝ))^power P+1/(r-l)^power P)) :
    powerWindows P (2*(|K|+1)) r z := by
  intro l hl
  have hv : 0 ≤ min (l:ℝ) (r-l-1) := le_min (Nat.cast_nonneg _) (by linarith)
  have h₁ := min_le_left (l:ℝ) (r-l-1)
  have h₂ := min_le_right (l:ℝ) (r-l-1)
  have he : 0 < r-(l:ℝ) := by linarith
  have hi : 1/(1+(l:ℝ))^power P ≤ 1/(1+min (l:ℝ) (r-l-1))^power P :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hj : 1/(r-l)^power P ≤ 1/(1+min (l:ℝ) (r-l-1))^power P :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  refine (h l hl).trans ((mul_le_mul ((le_abs_self K).trans
    (le_add_of_nonneg_right zero_le_one)) (add_le_add hi hj) (by positivity) (by positivity)).trans_eq ?_)
  ring

theorem initial_windows {z : Path g} {j : ℕ} (hK : 0 < K)
    (h : ∀ l : ℕ, l ≤ j → window P z l ≤ K/(1+(l:ℝ))^power P) :
    powerWindows P K ((j:ℝ)+1) z := by
  intro l hl
  apply (h l (by exact_mod_cast (show (l:ℝ) ≤ j by linarith))).trans
  have hv : 0 ≤ min (l:ℝ) ((j:ℝ)+1-l-1) := le_min (Nat.cast_nonneg _) (by linarith)
  exact div_le_div_of_nonneg_left hK.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (min_le_left ..) _) _)

theorem profile_zero (hT : Tendsto T atTop atTop) {n : ℕ} (hn : 0 < n)
    (K : ℝ) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun j => profile n K (T j) (T j*t)) atTop (𝓝 0) := by
  have hh : Tendsto (fun j => min (T j*t) (T j-T j*t)) atTop atTop := by
    simp_rw [show ∀ j, T j-T j*t = T j*(1-t) by intro j;ring]
    refine tendsto_atTop.mpr (fun r => ?_)
    filter_upwards [(hT.atTop_mul_const ht.1).eventually (eventually_ge_atTop r),
      (hT.atTop_mul_const (sub_pos.mpr ht.2)).eventually (eventually_ge_atTop r)]
      with i h₁ h₂ using le_min h₁ h₂
  exact ((tendsto_pow_atTop hn.ne').comp (tendsto_atTop_add_const_left _ 1 hh)).const_div_atTop _

theorem stateLimit.not_moving (h : stateLimit T y Γ) (hp : Model P)
    (hR : 0 ≤ R) (hx : x ∈ initialBall g R) (ho : optimizing P x T u y)
    (hK : 0 < K) (hw : ∀ i, powerWindows P K (T i) (y i)) : ¬movingPath P Γ := by
  obtain ⟨A,hA,ha⟩ := recover hp hR hK
  choose b hb he using fun i => ha hx (ho.2 i).2 ⟨(ho.2 i).1.le,le_rfl⟩ (hw i)
  have hl (s : ℝ) (hs : s ∈ Ioo 0 1) : Tendsto b atTop (𝓝 (Γ s)) := by
    refine trace_to_well (Switch.Spectral.OnIntervals.pointwise h hs)
      (profile_zero ho.1 (tailPower_one P) A hs) ?_
    intro j
    rw [dist_eq_norm]
    exact he j _ ⟨mul_nonneg (ho.2 j).1.le hs.1.le,
      mul_le_of_le_one_right (ho.2 j).1.le hs.2.le⟩
  rintro ⟨_,_,_,_,s,hs,t,ht,hne⟩
  exact hne (tendsto_nhds_unique (hl s hs) (hl t ht))

theorem succeeds.one_of_twoSided (hs : succeeds P k φ) (hp : Model P)
    (hw : twoSidedObservation P) : OneWell P := by
  by_contra hn
  obtain ⟨R,O,b,hR,hO,_,⟨hb,hb'⟩,hh⟩ := hs.open_slow hp hn
  obtain ⟨K,D,hD,hd,ht⟩ := hw R hR
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp (hd hb) O hO hb'
  obtain ⟨A,_,ha⟩ := hh x ⟨hD hx',hx⟩
  obtain ⟨T,u,y,ho,he⟩ := ht x hx'
  obtain ⟨σ,Γ,hσ,hm,hl,_⟩ := ha T u y ho
  exact hl.not_moving hp hR.le (hD hx') (ho.subseq hσ)
    (show 0 < 2*(|K|+1) by positivity) (fun i => complete_windows (he (σ i))) hm

end HeatRigidity
