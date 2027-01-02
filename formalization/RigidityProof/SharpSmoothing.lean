module

public import RigidityProof.SharpHeat
public import RigidityProof.Scales

/-!
## Global smoothing from a bounded forcing and the exact integral H₀
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T R M : ℝ} {x c : H g} {y z W : Path g} {u : Input g}

theorem free_norm_integral (hg : Allowed g) (hy : LinearHeat T x 0 y) (hx : Positive x) :
    ∫ r, ‖y r‖ ∂dt 0 T ≤ Bounds.H₀ g * mass x := by
  have hi := kernelBound_integrable hg
  have hs : dt 0 T ≤ volume.restrict (Ioi (0:ℝ)) := by
    rw [dt,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  have h : (∫ r, kernelBound g r ∂dt 0 T) ≤ Bounds.H₀ g := by
    apply integral_mono_measure hs _ hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact kernelBound_nonneg _ (le_of_lt hr)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (mass_nonneg x))
  rw [← integral_mul_const]
  refine integral_mono_ae hy.continuous.norm.integrableOn_Icc ((Integrable.mono_measure hi hs).mul_const _) ?_
  filter_upwards [dt_ae 0 T] with r hr
  exact free_estimate hg (hy.restrict hr.1.le hr.2.le) hx hr.1

theorem forced_pair (hg : Allowed g) (hy : LinearHeat T x W y) (hz : LinearHeat T c 0 z)
    (hc : Positive c) (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ⟪y T,c⟫_ℝ ≤ ⟪x,z T⟫_ℝ + Bounds.H₀ g * M * mass c := by
  rw [hy.dual hz,mul_comm (Bounds.H₀ g),mul_assoc]
  apply add_le_add_right
  have hi : Integrable (fun r => ‖z (T-r)‖) (dt 0 T) :=
    (backwards_cont hz.continuous).norm.integrableOn_Icc
  have he : (∫ r, ‖z (T-r)‖ ∂dt 0 T) = ∫ r, ‖z r‖ ∂dt 0 T :=
    (backwards_whole T).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding
      (fun r => ‖z r‖)
  apply le_trans _ (mul_le_mul_of_nonneg_left (free_norm_integral hg hz hc) hM)
  rw [← he,← integral_const_mul]
  apply integral_mono_ae (dt_inner_integrable hy.forcing (dt_memLp (backwards_cont hz.continuous) _))
    (hi.const_mul _)
  filter_upwards [hm] with r hr using ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem forced_upper (hg : Allowed g) (hy : LinearHeat T x W y)
    (hR : 0 ≤ R) (hx : ∀ᵐ ξ ∂dx g, x ξ ≤ R)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ R + Bounds.H₀ g * M := by
  apply upper_of_pairing (add_nonneg hR (mul_nonneg (Bounds.H₀_nonneg g) hM))
  intro q hq
  obtain ⟨z,hz⟩ := free_exists hg hy.nonneg q
  have ht := right_mem_Icc.mpr hy.nonneg
  have h := ((hz.positive_free hg hq ht).inner_upper hx).trans
    (mul_le_mul_of_nonneg_left (hz.mass_le hg hq ht) hR)
  rw [real_inner_comm] at h
  rw [add_mul]
  exact (forced_pair hg hy hz hq hm hM).trans (add_le_add_left h _)

theorem forced_delayed (hg : Allowed g) (hy : LinearHeat T x W y) (ht : 0 < T)
    (hx : ‖x‖ ≤ R) (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ kernelBound g T * R + Bounds.H₀ g * M := by
  have hR := (norm_nonneg _).trans hx
  apply upper_of_pairing (add_nonneg (mul_nonneg (kernelBound_nonneg g ht.le) hR)
    (mul_nonneg (Bounds.H₀_nonneg g) hM))
  intro q hq
  obtain ⟨z,hz⟩ := free_exists hg hy.nonneg q
  have h := ((le_abs_self _).trans (abs_real_inner_le_norm x (z T))).trans
    (mul_le_mul hx (free_estimate hg hz hq ht) (norm_nonneg _) hR)
  rw [add_mul,mul_comm _ R,mul_assoc]
  exact (forced_pair hg hy hz hq hm hM).trans (add_le_add_left h _)

theorem sharp_bounded (hp : Model P) (hy : Heat P T x u y)
    (hR : 0 ≤ R) (hx : BoundedBy x R) (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (y T) (R + Bounds.H₀ g * M) := by
  obtain ⟨z,hz,_⟩ := (pure_model hp.geometry).heat_exists hy.1 (magnitude x)
    (magnitude_input hy.2.1)
  have h := forced_upper hp.geometry (hz.linear hp.geometry) hR
    ((magnitude_ae x).and hx |>.mono fun _ h' => h'.1.le.trans h'.2)
    (by simpa only [force,LinearIsometry.norm_map,Function.comp_apply,magnitude_norm]) hM
  exact (hy.dominated hp hz).and h |>.mono fun _ h' => h'.1.trans h'.2

theorem sharp_delayed (hp : Model P) (hy : Heat P T x u y) (ht : 0 < T)
    (hx : ‖x‖ ≤ R) (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (y T) (kernelBound g T * R + Bounds.H₀ g * M) := by
  obtain ⟨z,hz,_⟩ := (pure_model hp.geometry).heat_exists hy.1 (magnitude x)
    (magnitude_input hy.2.1)
  have h := forced_delayed hp.geometry (hz.linear hp.geometry) ht
    ((magnitude_norm x).le.trans hx)
    (by simpa only [force,LinearIsometry.norm_map,Function.comp_apply,magnitude_norm]) hM
  exact (hy.dominated hp hz).and h |>.mono fun _ h' => h'.1.trans h'.2

end HeatRigidity
