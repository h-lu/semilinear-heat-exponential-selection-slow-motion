module

public import RigidityProof.ShortMotion

/-!
## Oscillation on a unit interval with a preceding unit
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {s t l r T : ℝ} {b : H g} {y : Path g} {u : Input g}

theorem Segment.integrable (hy : Segment P u y s t) (hp : Model P) :
    Integrable (fun r => pairDistSq P (y r) (u r)) (dt s t) := by
  have he : MeasurePreserving (fun r => -s+r) (dt s t) (dt 0 (t-s)) := by
    simpa [sub_eq_neg_add] using dt_offset (-s) s t
  have h := (he.integrable_comp (dissipation_integrable hp hy).aestronglyMeasurable).mpr
    (dissipation_integrable hp hy)
  simpa [Function.comp_def,offset] using h

theorem Segment.mono (hy : Segment P u y s t) (hp : Model P) (hl : s ≤ l) (hr : r ≤ t) :
    dissipation P y u l r ≤ dissipation P y u s t :=
  integral_mono_measure (dt_mono hl hr) (Eventually.of_forall fun _ => pairDistSq_nonneg _ _ _)
    (hy.integrable hp)

theorem Segment.add (hy : Segment P u y s t) (hp : Model P) (hl : l ∈ Icc s t) :
    dissipation P y u s l + dissipation P y u l t = dissipation P y u s t :=
  dt_integral_add hl.1 hl.2 (hy.integrable hp)

theorem Segment.cut (hy : Segment P u y s t) (hp : Model P) :
    ∃ w ∈ Icc s t, ∃ b ∈ wells P, (t-s) * ‖y w - b‖^2 ≤ dissipation P y u s t := by
  obtain ⟨w,hw,b,hb,he⟩ := nearest_cut hp hy le_rfl hy.1 le_rfl
  rw [dissipation_part,sub_zero] at he
  exact ⟨s+w,offset_range hy.order w hw,b,hb,he⟩

theorem Segment.short (hy : Segment P u y s t) (hp : Model P)
    (hb : b ∈ wells P) (hl : t-s ≤ 2) :
    ‖y t-b‖ ≤ Cs P * (‖y s-b‖ + Real.sqrt (dissipation P y u s t)) := by
  simpa only [offset_end,dissipation_part] using short_motion hp hy hb hl

theorem Segment.unit (hy : Segment P u y (s-1) t) (hp : Model P)
    (hs : s ≤ t) (ht : t-s ≤ 1) :
    ∃ b ∈ wells P, ∀ w ∈ Icc s t,
      ‖y w - b‖ ≤ 2 * Cs P * Real.sqrt (dissipation P y u (s-1) t) := by
  have hu := hy.part hp.geometry le_rfl (sub_le_self _ zero_le_one) hs
  obtain ⟨r,hr,b,hb,he⟩ := hu.cut hp
  rw [show s-(s-1) = 1 by ring,one_mul] at he
  have hl := Real.le_sqrt_of_sq_le (he.trans (hy.mono hp le_rfl hs))
  refine ⟨b,hb,fun w hw => ?_⟩
  have hw' := hy.part hp.geometry hr.1 (hr.2.trans hw.1) hw.2
  apply (hw'.short hp hb (by linarith only [hr.1,hw.2,ht])).trans
  rw [mul_assoc, mul_left_comm, two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hl (Real.sqrt_le_sqrt (hy.mono hp hr.1 hw.2))) (Cs_pos hp).le

theorem Segment.swing (hy : Segment P u y (s-1) t) (hp : Model P)
    (hs : s ≤ t) (ht : t-s ≤ 1) :
    ‖y t-y s‖ ≤ 4 * Cs P * Real.sqrt (dissipation P y u (s-1) t) := by
  obtain ⟨b,_,he⟩ := hy.unit hp hs ht
  have hh := norm_sub_le_norm_sub_add_norm_sub (y t) b (y s)
  rw [norm_sub_rev b] at hh
  linarith only [hh,he t (right_mem_Icc.mpr hs),he s (left_mem_Icc.mpr hs)]

theorem Segment.near (hy : Segment P u y (t-1) t) (hp : Model P) :
    Metric.infDist (y t) (wells P) ≤ 2 * Cs P * Real.sqrt (dissipation P y u (t-1) t) := by
  obtain ⟨b,hb,he⟩ := hy.unit hp le_rfl (by linarith)
  simp_rw [← dist_eq_norm] at he
  exact (Metric.infDist_le_dist_of_mem hb).trans (he t ⟨le_rfl,le_rfl⟩)

end HeatRigidity
