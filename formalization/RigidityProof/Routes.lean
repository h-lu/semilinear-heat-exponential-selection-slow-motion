module

public import RigidityProof.Geometry

/-!
## Uniform Lipschitz paths inside the steady set
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {E : Type} [NormedAddCommGroup E] {M : Set E} {x y z : E} {K L : ℝ}

def Travels (M : Set E) (x y : E) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ f : ℝ → E, (∀ t, f t ∈ M) ∧ (∀ t ≤ 0, f t = x) ∧
    (∀ t, 1 ≤ t → f t = y) ∧ ∀ s t, ‖f s-f t‖ ≤ K * |s-t|

theorem Travels.mono (h : Travels M x y K) (hl : K ≤ L) : Travels M x y L := by
  obtain ⟨hk,f,hm,h₀,h₁,hf⟩ := h
  exact ⟨hk.trans hl,f,hm,h₀,h₁,fun s t =>
    (hf s t).trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))⟩

theorem Travels.symm (h : Travels M x y K) : Travels M y x K := by
  obtain ⟨hk,f,hm,h₀,h₁,hf⟩ := h
  refine ⟨hk,fun t => f (1-t),fun t => hm _,fun t ht => h₁ _ (by linarith),
    fun t ht => h₀ _ (by linarith),fun s t => ?_⟩
  simpa only [show 1-s-(1-t) = t-s by ring,abs_sub_comm t s] using hf (1-s) (1-t)

theorem Travels.trans (h : Travels M x y K) (h' : Travels M y z L) :
    Travels M x z (2*(K+L)) := by
  obtain ⟨hk,f,hm,h₀,h₁,hf⟩ := h
  obtain ⟨hl,p,hp,h₂,h₃,hq⟩ := h'
  refine ⟨by positivity,fun t => f (2*t)-y+p (2*t-1),?_,?_,?_,?_⟩
  · intro t
    dsimp only
    rcases le_total (2*t) 1 with ht | ht
    · rw [h₂ (2*t-1) (by linarith),sub_add_cancel]
      exact hm _
    rw [h₁ _ ht,sub_self,zero_add]
    exact hp _
  · intro t ht
    dsimp only
    rw [h₀ (2*t) (by linarith),h₂ (2*t-1) (by linarith),sub_add_cancel]
  · intro t ht
    dsimp only
    rw [h₁ (2*t) (by linarith),h₃ (2*t-1) (by linarith),sub_self,zero_add]
  intro s t
  rw [show f (2*s)-y+p (2*s-1)-(f (2*t)-y+p (2*t-1)) =
    (f (2*s)-f (2*t))+(p (2*s-1)-p (2*t-1)) by abel]
  refine (norm_add_le _ _).trans ((add_le_add (hf _ _) (hq _ _)).trans_eq ?_)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem Travels.steps (h : Travels M x y K) {n : ℕ} (hn : 0 < n) :
    ∃ b : ℕ → E, (∀ i, b i ∈ M) ∧ b 0 = x ∧ b n = y ∧
      ∀ i, ‖b i - b (i+1)‖ ≤ K/n := by
  obtain ⟨_,f,hm,h₀,h₁,hf⟩ := h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨fun i => f (i/n),fun i => hm _,by simpa using h₀ 0 le_rfl,
    h₁ _ (div_self hn'.ne').ge,fun i => ?_⟩
  refine (hf _ _).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_one,← sub_div,show (i:ℝ)-(i+1) = -1 by ring,abs_div,
    abs_neg,abs_one,abs_of_pos hn',mul_one_div]

theorem LocalChart.routes [InnerProductSpace ℝ E] {d : ℕ} (C : LocalChart M x d) :
    ∃ K, ∀ᶠ y in 𝓝[M] x, Travels M x y K := by
  obtain ⟨K,S,hS,hs⟩ := (C.smooth.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    (C.graph.and (show ∀ᶠ a in 𝓝 (0 : Coord d), a ∈ S from hS))
  refine ⟨K*δ,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [C.through (Metric.ball_mem_nhds 0 hδ),C.covers] with y hy he h
  let a := C.coordinate y
  have ha : ‖a‖ < δ := mem_ball_zero_iff.mp hy
  let p := projIcc (0:ℝ) 1 zero_le_one
  let q := fun t => ((p t : ℝ) • a)
  have hq (t) := hd (q t) (by
    rw [mem_ball_zero_iff, show q t = (p t : ℝ) • a from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (p t).2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (p t).2.2) ha)
  refine ⟨by positivity,C.f ∘ q,fun t => (hq t).1.1,?_,?_,?_⟩
  · intro t ht
    simp [q,p,projIcc,ht,C.center]
  · intro t ht
    have ha' : C.f a = y := he h
    simp [q,p,projIcc,ht,ha']
  intro s t
  rw [Function.comp_apply,Function.comp_apply,← dist_eq_norm]
  refine (hs.dist_le_mul _ (hq s).2 _ (hq t).2).trans ?_
  have hi := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul s t
  change dist (p s : ℝ) (p t : ℝ) ≤ ((1:NNReal):ℝ) * _ at hi
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at hi
  rw [dist_eq_norm,show q s - q t = ((p s : ℝ) - (p t : ℝ)) • a from (sub_smul _ _ _).symm,
    norm_smul,Real.norm_eq_abs,mul_assoc,mul_comm δ]
  gcongr

end HeatRigidity
