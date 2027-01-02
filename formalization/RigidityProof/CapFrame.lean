module

public import RigidityProof.EnvelopeEnergy
public import RigidityProof.UniformState
public import RigidityProof.Extension

/-!
## Entering the comparison domain with the prescribed constants, Appendix B
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds
variable {T t R : ℝ} {x : H g} {y : Path g} {u : Input g}

theorem K₀_one (hp : Model P) : 1 ≤ K₀ P := by
  have hd := kd_pos hp
  have ht := τ_pos hp.geometry
  have h₀ : 1 ≤ Kd P := (by norm_num : (1:ℝ) ≤ 32).trans (kd_ge hp)
  exact le_trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
    (show 1 ≤ reserve P by
      unfold reserve
      exact (h₀.trans (le_add_of_nonneg_right (by positivity))).trans
        (le_add_of_nonneg_right (by positivity)))) (reserve_le hp)

theorem Y_ge (hp : Model P) (R : ℝ) : R ≤ Y P R := by
  apply Real.le_sqrt_of_sq_le
  have hn : 1 ≤ (max 1 (vΩ g))^2 := one_le_pow₀ (le_max_left _ _)
  exact ((le_mul_of_one_le_left (sq_nonneg R) hn).trans
    (le_add_of_nonneg_left zero_le_one)).trans
      (le_mul_of_one_le_left (by positivity) (K₀_one hp))

theorem rM_le (P : Problem g) : rM P ≤ r P :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem well_sizes (hp : Model P) (hx : x ∈ wells P) :
    BoundedBy x (r P) ∧ ‖steadyInput P x‖ ≤ Y P (r P) := by
  obtain ⟨G,D,hg,_⟩ := well_dirichlet hx
  have h := (steadySizes_max hp).2 (show gradientLength G + supSize x + ‖steadyInput P x‖
    ∈ steadySizes P from ⟨_,_,_,steadyInput_mem hx,hg,rfl⟩)
  have hi := h.trans (rM_le P)
  have he : 0 ≤ gradientLength G := Real.sqrt_nonneg _
  exact ⟨(supSize_bound (well_mem_top hp hx)).mono
    (by linarith only [he,hi,norm_nonneg (steadyInput P x)]),
    le_trans (by linarith only [he,hi,supSize_nonneg x]) (Y_ge hp (r P))⟩

theorem cap_size (hp : Model P) :
    F₀ P + (2*Y P (r P) + U₀ P (r P)) ≤ (scales P).cap := by
  rw [scales_eq]
  change _ ≤ cap P
  have hm : 0 ≤ rM P := steadySizes_nonneg hp
  unfold cap Pr
  linarith only [J₀_nonneg hp,r_nonneg hp,hm]

theorem input_cap (hp : Model P) : U₀ P (r P) ≤ (scales P).cap := by
  linarith only [cap_size hp,Y_nonneg P (r P),F₀_nonneg hp]

theorem combined_cap (hp : Model P) (hx : BoundedBy x (F₀ P))
    (hg : ∃ G : Gradient g, ZeroTrace x G ∧ gradientLength G ≤ 2*Y P (r P) + U₀ P (r P)) :
    inCap P x := by
  obtain ⟨G,hG,hb⟩ := hg
  exact ⟨G,hG,hx.mono (by linarith only [cap_size hp,hb])⟩

theorem after_cap (hp : Model P) (hy : Heat P T x u y) (hs : StateBound y T (Y P (r P)))
    (hu : ∀ᵐ t ∂dt 0 T, ‖u t‖ ≤ U₀ P (r P)) (ht : t ∈ Icc 1 T) :
    inCap P (y t) := by
  have hm := U₀_nonneg hp (r P)
  apply combined_cap hp
  · have ha : 0 ≤ t-1/2 := by linarith only [ht.1]
    have hb : t-1/2 ≤ t := by linarith
    have hz := hy.part hp.geometry ha hb ht.2
    have hw : ∀ᵐ r' ∂dt 0 (t-(t-1/2)), ‖offset (t-1/2) u r'‖ ≤ U₀ P (r P) :=
      (dt_offset_zero (t-1/2) t).quasiMeasurePreserving.ae (ae_mono (dt_mono ha ht.2) hu)
    have h := sharp_delayed hp hz (by linarith) (hs _ ⟨ha,hb.trans ht.2⟩) hw hm
    rw [offset_end,sub_sub_cancel] at h
    exact h.mono (by unfold F₀; linarith only [r_nonneg hp])
  · obtain ⟨G,hG,hb⟩ := trace_after_one hp hy hs hm hu ht
    exact ⟨G,hG,by linarith only [hb,Y_nonneg P (r P)]⟩

theorem early_cap (hp : Model P) (hy : Heat P T x u y) (hx : x ∈ wells P)
    (hs : StateBound y T (Y P (r P))) (hu : ∀ᵐ t ∂dt 0 T, ‖u t‖ ≤ U₀ P (r P))
    (ht : t ∈ Icc 0 T) (ht' : t ≤ 1) : inCap P (y t) := by
  have hm := U₀_nonneg hp (r P)
  have hY := Y_nonneg P (r P)
  obtain ⟨hr,ha⟩ := well_sizes hp hx
  have hy' := hy.restrict hp.geometry ht.1 ht.2
  have hu' : ∀ᵐ t' ∂dt 0 t, ‖u t'‖ ≤ U₀ P (r P) := ae_mono (dt_mono le_rfl ht.2) hu
  apply combined_cap hp
  · exact (sharp_bounded hp hy' (r_nonneg hp) hr hu' hm).mono
      (add_le_add_left (le_add_of_nonneg_right
        (mul_nonneg (kernelBound_nonneg _ (by norm_num)) hY)) _)
  apply trace_of_envelope hp (by positivity)
  intro ε he
  have hd := (steady_iff_drift hp.geometry).mp (steadyInput_mem hx).1
  have h₀ := (envelope_drift hp he hd).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [LinearIsometry.norm_map] at h₀
  have h₁ := hs 0 (left_mem_Icc.mpr hy.1)
  rw [hy.2.2.2.1] at h₁
  have hh := h₀.trans (mul_le_mul h₁ ha (norm_nonneg _) hY)
  linarith only [hh,envelope_growth hp he hy' hu',mul_le_mul_of_nonneg_right ht'
    (sq_nonneg (U₀ P (r P))),mul_nonneg hm hY,sq_nonneg (Y P (r P))]

end Bounds

end HeatRigidity
