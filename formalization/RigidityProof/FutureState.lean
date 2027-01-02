module

public import RigidityProof.CalibratedRay

/-!
## The future state controls the bounded adjoint, uniformly in the starting time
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

variable {W : H g → ℝ} {T R S C s t : ℝ} {x b : H g} {hp : Model P}
  {U : ℕ → Input g} {Y Z : ℕ → Path g} {D : ℕ → ℝ} {A : ℕ → H g}
  {X : ℝ → E g}

theorem reverse_limit {p : Path g} {M B : ℝ} (hg : Allowed g)
    (hM : 0 ≤ M) (hb : ∀ t : ℝ, s ≤ t → ‖p t‖ ≤ B)
    (hh : ∀ t : ℝ, s < t → ∃ q, Primitive s t p q ∧
      ∀ᵐ r ∂dt s t, gap g * ‖p r‖^2 + ⟪p r,-q r⟫_ℝ ≤ ‖p r‖*M) :
    ‖p s‖ ≤ M / gap g := by
  have hk := gap_pos hg
  apply le_of_sq_le_sq _ (by positivity)
  have ht := ((exp_neg_tendsto hk).mul_const (B^2)).add_const ((M/gap g)^2)
  rw [zero_mul,zero_add] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hs : s < s+r := lt_add_of_pos_right _ hr
  obtain ⟨q,hq,he⟩ := hh _ hs
  have hi := Primitive.reverse_decay hs.le hg hq he
  rw [add_sub_cancel_left,← div_pow] at hi
  exact hi.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb _ hs.le) 2)
      (Real.exp_pos _).le) _)

theorem box_mono {a : E g} (ha : a ∈ box g S) (h : S ≤ R) : a ∈ box g R :=
  ⟨ha.1.mono h,ha.2.mono h⟩

theorem box_norm {a : E g} (ha : a ∈ box g S) : ‖a‖ ≤ S*‖ones g‖ :=
  max_le ha.1.norm_le ha.2.norm_le

theorem future_lip (hp : Model P) (S : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {X Y : ℝ → E g} {s d : ℝ}, 0 ≤ s → 0 ≤ d →
      Arc 0 (Ici 0) X (field hp ∘ X) → Arc 0 (Ici 0) Y (field hp ∘ Y) →
      (∀ t : ℝ, s ≤ t → X t ∈ box g S ∧ Y t ∈ box g S ∧ ‖(X t).1-(Y t).1‖ ≤ d) →
      ‖X s-Y s‖ ≤ L*d := by
  obtain ⟨K,hK,hk⟩ := field_lip hp S
  have hg := gap_pos hp.geometry
  refine ⟨max 1 (K/gap g),le_max_left ..,?_⟩
  intro X Y s d hs hd hx hy h
  refine max_le ((h s le_rfl).2.2.trans (le_mul_of_one_le_left hd (le_max_left ..))) ?_
  rw [max_mul_of_nonneg _ _ hd,div_mul_eq_mul_div]
  apply le_max_of_le_right
  apply reverse_limit (p := lastPart (X-Y)) (B := S*‖ones g‖+S*‖ones g‖)
    hp.geometry (by positivity)
  · intro t ht
    exact (norm_sub_le _ _).trans (add_le_add (h _ ht).1.2.norm_le (h _ ht).2.1.2.norm_le)
  intro t ht
  obtain ⟨q,j,hq,he⟩ := (hx.sub hy).strong_right hp.geometry
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)) ht (lt_add_one t)
  refine ⟨q,hq.primitive,?_⟩
  filter_upwards [he,hq.2.2.2,dt_ae_closed s t] with r hv hj hr
  obtain ⟨ha,hb,hc⟩ := h r hr.1
  let Z := ((X r).1,(Y r).2)
  have hi := hk Z ⟨ha.1,hb.2⟩ _ hb
  have hz : ‖Z-Y r‖ ≤ d := max_le hc (by simp [Z,hd])
  have hh := (show ‖(field hp Z-field hp (Y r)).2‖ ≤ ‖field hp Z-field hp (Y r)‖ from
    le_max_right ..).trans (hi.trans (mul_le_mul_of_nonneg_left hz hK.le))
  have hm := field_vertical (X := X r) (Y := Z) hp rfl
  have hu : -q r = j r - Q P (X r).1 (lastPart (X-Y) r) -
      (field hp Z-field hp (Y r)).2 := by
    simp only [total,zero_apply,zero_add,Pi.sub_apply,Function.comp_apply] at hv
    rw [hv,← sub_add_sub_cancel (field hp (X r)) (field hp Z) (field hp (Y r)),
      hm,Prod.snd_add]
    change -(_ + _ - _) = _ - Q P (X r).1 ((X r).2-Z.2) - _
    abel
  rw [hu,inner_sub_right,inner_sub_right,sub_eq_add_neg _ ⟪_,(field hp Z-field hp (Y r)).2⟫_ℝ]
  have hl := (neg_le_abs _).trans ((abs_real_inner_le_norm (lastPart (X-Y) r)
    (field hp Z-field hp (Y r)).2).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
  linarith only [hj.energy hp.geometry,Q_pos hp ha.1 (lastPart (X-Y) r),hl]

end Hamilton

end HeatRigidity
