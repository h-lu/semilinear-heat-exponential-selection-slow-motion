module

public import RigidityProof.RestAffine
public import RigidityProof.Observations

/-!
## Backward uniqueness at linear growth and the velocity identities of Lemma 4.1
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

theorem linear_zero {d C : ℝ} (hd : 0 ≤ d) (h : ∀ t : ℝ, 0 < t → t*d ≤ C) :
    d = 0 := by
  by_contra! he
  have hp := hd.lt_of_ne he.symm
  have ht := h ((|C|+1)/d) (by positivity)
  rw [div_mul_cancel₀ _ he] at ht
  linarith only [ht,le_abs_self C]

theorem reverse_zero (hg : Allowed g) {p : Path g} (hl : ∀ t : ℝ, 0 ≤ t → ‖p t‖ ≤ L*(1+t))
    (h : ∀ t : ℝ, 0 < t → ∃ q, Primitive 0 t p q ∧
      ∀ᵐ w ∂dt 0 t, gap g*‖p w‖^2+⟪p w,-q w⟫_ℝ ≤ 0) : p 0 = 0 := by
  obtain ⟨K,hK,hk⟩ := exp_to_power (gap_pos hg) 3
  suffices ‖p 0‖^2 = 0 by simpa using this
  apply linear_zero (C := K*L^2) (sq_nonneg _)
  intro t ht
  obtain ⟨q,hq,he⟩ := h t ht
  have hh := Primitive.reverse_decay (M := 0) ht.le hg hq (by simpa only [mul_zero] using he)
  simp only [sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] at hh
  have hv := mul_le_mul (hk (1+t) t (by positivity) (by linarith))
    (pow_le_pow_left₀ (norm_nonneg _) (hl t ht.le) 2) (sq_nonneg _) (by positivity)
  refine (mul_le_mul (show t ≤ 1+t by linarith) (hh.trans hv) (sq_nonneg _) (by positivity : 0 ≤ 1+t)).trans_eq ?_
  field_simp

namespace Rest

theorem no_motion (h : Rest hp b a R X Y) (ha : a ≠ 0)
    (hy : ∀ t, (X t).1 = t • v) : v = 0 := by
  have he : ‖a • v‖ = 0 := by
    apply linear_zero (C := R*‖ones g‖+‖b‖) (norm_nonneg _)
    intro t ht
    have hb : BoundedBy (b + a • (Y t).1) R := (h.bounded t).1
    rw [← h.same,hy,smul_comm] at hb
    have hv := norm_sub_le (b+t • a • v) b
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hv
    exact hv.trans (add_le_add_left hb.norm_le _)
  exact (smul_eq_zero.mp (norm_eq_zero.mp he)).resolve_left ha

theorem force_zero (hp : Model P) (b : H g) (a : ℝ) : force hp b a 0 = 0 := by
  by_cases ha : a = 0 <;> simp [force,ha,lift]

theorem dual_linear (h : Rest hp b a R X Y) (hy : ∀ t, (X t).1 = t • v) :
    ∃ r : H g, ∀ t : ℝ, (Y t).2 = t • r := by
  have hz (t : ℝ) : (Y t).1 = t • v := (h.same _).symm.trans (hy t)
  by_cases ha : a = 0
  · subst a
    refine ⟨(Y 1).2,fun t => ?_⟩
    have he : Graph 0 (t • Y 1) (-force hp b 0 (t • Y 1)) := by
      simpa [force] using (h.fixed 1).smul t
    have hi : (Y t).1 = (t • Y 1).1 := by rw [Prod.smul_fst,hz,hz,one_smul]
    exact congrArg Prod.snd (vertical_unique h.well hi (h.bounded t).1 (h.fixed t) he)
  have hv := h.no_motion ha hy
  refine ⟨0,fun t => ?_⟩
  have he : Graph 0 (0 : E g) (-force hp b a 0) := by
    rw [force_zero,neg_zero,graph_iff hp.geometry];simp
  have hi : (Y t).1 = (0 : E g).1 := by rw [hz,hv,smul_zero];rfl
  rw [vertical_unique h.well hi (h.bounded t).1 (h.fixed t) he,smul_zero,Prod.snd_zero]

theorem linear_costate (h : Rest hp b a R X Y) (hy : ∀ t, (X t).1 = t • v)
    (hr : ∀ t : ℝ, (Y t).2 = t • r) (hz : Dirichlet z (Q P b z-r))
    (hl : ∀ t : ℝ, ‖X t‖ ≤ L*(1+|t|)) : (X 0).2 = z := by
  let p : Path g := fun t => (X t).2-(t • r+z)
  have hb (t : ℝ) : (lift P b a (Y t)).1 = b := by
    rw [lift,Prod.fst_add,Prod.smul_fst,← h.same,hy]
    by_cases ha : a = 0
    · simp [ha,label]
    rw [h.no_motion ha hy,smul_zero,smul_zero,add_zero];rfl
  suffices p 0 = 0 by simpa [p,sub_eq_zero] using this
  apply reverse_zero (L := L+‖r‖+‖z‖) hp.geometry
  · intro t ht
    have hi := (show ‖(X t).2‖ ≤ ‖X t‖ from le_max_right ..).trans (hl t)
    have hj := norm_add_le (t • r) z
    rw [abs_of_nonneg ht] at hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hj
    unfold p
    linarith only [hi,hj,norm_sub_le (X t).2 (t • r+z),norm_nonneg r,mul_nonneg ht (norm_nonneg z)]
  intro t ht
  obtain ⟨q,j,hq,he⟩ := h.arc.strong_right hp.geometry (subset_univ _) ht (lt_add_one t)
  have hu : Primitive 0 t (fun w => w • r+z) (fun _ => r) := by
    refine ⟨integrable_const _,fun w hw => ?_⟩
    dsimp only
    rw [integral_const,dt_univ hw.1,sub_zero,zero_smul,zero_add,add_comm]
  refine ⟨_,hq.primitive.sub hu,?_⟩
  filter_upwards [hq.2.2.2,he] with w hw he
  have hd := (hw.sub (h.graphs w).2).sub hz
  have hv := congrArg Prod.snd (h.vertical w)
  simp only [Prod.snd_sub,error,hb] at hv
  simp only [total,zero_apply,zero_add,Function.comp_apply] at he
  have h₁ : p w = (lastPart X w-(Y w).2)-z := by rw [hr,sub_sub];rfl
  have h₂ : -(q w-r) = j w-(force hp b a (Y w)).2-(Q P b z-r)-Q P b (p w) := by
    rw [h₁,lastPart,map_sub,← hv,he]; abel
  change gap g * ‖p w‖^2 + ⟪p w,-(q w-r)⟫_ℝ ≤ 0
  rw [h₂,inner_sub_right]
  rw [← h₁] at hd
  linarith only [hd.energy hp.geometry,Q_pos hp (well_bound hp h.well) (p w)]

end Rest
end Hamilton

end HeatRigidity
