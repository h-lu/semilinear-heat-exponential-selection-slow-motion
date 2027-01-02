module

public import RigidityProof.Bounds

/-!
## Well-definedness of all the prescribed scales (Theorem 2.3)
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds

theorem vΩ_nonneg (g : Geometry) : 0 ≤ vΩ g := Real.sqrt_nonneg _
theorem vω_nonneg (g : Geometry) : 0 ≤ vω g := Real.sqrt_nonneg _
theorem Z₀_nonneg (P : Problem g) : 0 ≤ Z₀ P := Real.sqrt_nonneg _
theorem Y_nonneg (P : Problem g) (R : ℝ) : 0 ≤ Y P R := Real.sqrt_nonneg _

theorem H₀_nonneg (g : Geometry) : 0 ≤ H₀ g := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact kernelBound_nonneg g (le_of_lt ht)

theorem abs_max_nonneg (f : ℝ → ℝ) (r : ℝ) :
    0 ≤ sSup ((fun x => |f x|) '' Icc (-r) r) :=
  Real.sSup_nonneg fun _ ⟨_,_,he⟩ => he ▸ abs_nonneg _

theorem lam_pos (hg : Allowed g) : 0 < lam g := firstRate_pos hg

theorem exp_gap (hg : Allowed g) : 0 < 1 - Real.exp (-lam g) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (lam_pos hg)))

theorem K₀_pos (hp : Model P) : 0 < K₀ P := by
  have hb := hp.beta_pos
  have hl := lam_pos hp.geometry
  have he := exp_gap hp.geometry
  have hd : 0 < Kd P := by unfold Kd; positivity
  have hc : 0 < Cd P := by unfold Cd Ld; positivity
  have ht : 0 < Ce P := div_pos (by positivity) he
  unfold K₀ Cf
  positivity

theorem U₀_nonneg (hp : Model P) (R : ℝ) : 0 ≤ U₀ P R :=
  mul_nonneg (mul_nonneg (mul_nonneg (vω_nonneg _) hp.beta_pos.le) (H₀_nonneg _))
    (add_nonneg (Y_nonneg _ _) (Z₀_nonneg _))

theorem r_nonneg (hp : Model P) : 0 ≤ r P :=
  add_nonneg (steadySizes_nonneg hp) (Real.sqrt_nonneg _)

theorem F₀_nonneg (hp : Model P) : 0 ≤ F₀ P :=
  add_nonneg (add_nonneg (r_nonneg hp) (mul_nonneg (kernelBound_nonneg g (by norm_num))
    (Y_nonneg _ _))) (mul_nonneg (H₀_nonneg _) (U₀_nonneg hp _))

theorem J₀_nonneg (hp : Model P) : 0 ≤ J₀ P :=
  add_nonneg (U₀_nonneg hp _) (mul_nonneg (vΩ_nonneg _) (abs_max_nonneg _ _))

theorem Pr_pos (hp : Model P) : 0 < Pr P := by
  have hF := F₀_nonneg hp
  have hJ := J₀_nonneg hp
  have hr := r_nonneg hp
  have hu := U₀_nonneg hp (r P)
  have hy := Y_nonneg P (r P)
  unfold Pr
  positivity

theorem cap_ge (hp : Model P) : 1 + sSup (steadySizes P) ≤ cap P :=
  le_add_of_nonneg_right (Pr_pos hp).le

theorem cap_one (hp : Model P) : 1 ≤ cap P :=
  (le_add_of_nonneg_right (steadySizes_nonneg hp)).trans (cap_ge hp)

theorem Pc_nonneg (hp : Model P) : 0 ≤ Pc P :=
  add_nonneg (adjointSizes_nonneg hp) (mul_nonneg (mul_nonneg hp.beta_pos.le (H₀_nonneg _))
    (add_nonneg (mul_nonneg (vΩ_nonneg _) (zero_le_one.trans (cap_one hp))) (Z₀_nonneg _)))

theorem D_pos (hp : Model P) : 0 < D P :=
  add_pos_of_pos_of_nonneg hp.beta_pos (mul_nonneg (Pc_nonneg hp) (abs_max_nonneg _ _))

theorem Cs_pos (hp : Model P) : 0 < Cs P := by
  have h : 0 < d₀ P := div_pos (D_pos hp) (lam_pos hp.geometry)
  unfold Cs; positivity

theorem Cw_nonneg (hp : Model P) : 0 ≤ Cw P := by
  have h := exp_gap hp.geometry
  unfold Cw; positivity

theorem L_one (hp : Model P) : 1 ≤ L P := by
  have hv := vΩ_nonneg g
  have hc := zero_le_one.trans (cap_one hp)
  have hm : 0 ≤ Pm P := adjointSizes_nonneg hp
  have hd := D_pos hp
  have hu := Cs_pos hp
  have hw := Cw_nonneg hp
  have hl := lam_pos hp.geometry
  unfold L Cu
  iterate 6 apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_rfl

theorem L_pos (hp : Model P) : 0 < L P := zero_lt_one.trans_le (L_one hp)

theorem B_pos (hp : Model P) : 0 < B P := by
  have hl := L_pos hp
  unfold B; positivity

theorem μ₀_pos (hg : Allowed g) : 0 < μ₀ g :=
  lt_min one_pos (half_pos (lam_pos hg))

theorem α₀_pos (hp : Model P) : 0 < α₀ P := by
  have hu := μ₀_pos hp.geometry
  have hb := B_pos hp
  exact lt_min (half_pos hu) (by positivity)

theorem a_pos (hp : Model P) : 0 < a P := half_pos (α₀_pos hp)

theorem a_le (P : Problem g) : a P ≤ 1 := by
  have ht : μ₀ g ≤ 1 := min_le_left _ _
  have hc : α₀ P ≤ μ₀ g / 2 := min_le_left _ _
  unfold a
  linarith only [ht,hc]

theorem A_one (hp : Model P) : 1 ≤ A P := by
  have ha := α₀_pos hp
  have hd := L_pos hp
  have hl := lam_pos hp.geometry
  have hk : 0 ≤ Ky P := by unfold Ky; positivity
  exact (L_one hp).trans (le_mul_of_one_le_right hd.le
    (le_add_of_nonneg_right (by positivity)))

theorem entryAmp_ge (hp : Model P) (R : ℝ) :
    (scales P).exitAmp ≤ (scales P).entryAmp R := by
  rw [scales_eq]
  dsimp only
  have hd : 0 ≤ delay g R := by unfold delay; positivity
  have he := Real.one_le_exp_iff.mpr (mul_nonneg (a_pos hp).le (add_nonneg hd zero_le_one))
  exact ((le_mul_of_one_le_left (zero_le_one.trans (A_one hp)) he)).trans
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (U₀_nonneg hp R)).trans
      (le_add_of_nonneg_right (L_pos hp).le)) (Real.exp_pos _).le)

end Bounds

theorem scales_defined (hp : Model P) : scalesDefined P := by
  have hg := hp.geometry
  refine ⟨firstRate_least hg,firstRate_pos hg,kernelBound_integrable hg,?_,
    steadySizes_max hp,adjointSizes_max hp,?_⟩
  · exact fun b hb => ⟨_,_,steadyTriple hp hb,well_mem_top hp hb,price_mem_top hp hb⟩
  refine ⟨?_,?_,?_,?_,fun R _ => Bounds.entryAmp_ge hp R⟩ <;> rw [Bounds.scales_eq]
  · exact Bounds.cap_one hp
  · exact Bounds.a_pos hp
  · exact Bounds.a_le P
  · exact Bounds.A_one hp

end HeatRigidity
