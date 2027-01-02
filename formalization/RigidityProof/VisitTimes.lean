module

public import RigidityProof.Theorem24

/-!
## Strictly ordered interior times at separated levels
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {F : ℝ → ℝ} {δ η : ℝ} {Γ : Path g}

theorem first_level (hc : ContinuousOn F (Icc 0 1)) (hl : F 0 < δ) (hr : δ < F 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, F t = δ ∧ ∀ s ∈ Icc (0:ℝ) 1, F s = δ → t ≤ s := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc zero_le_one hc (show δ ∈ Icc (F 0) (F 1) from
    ⟨hl.le,hr.le⟩)
  let S := {s | s ∈ Icc (0:ℝ) 1 ∧ F s = δ}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) fun _ h => h.1
  obtain ⟨t,⟨⟨h₁,h₂⟩,ht⟩,h⟩ := hs.exists_isLeast ⟨z,hz,he⟩
  exact ⟨t,⟨h₁.lt_of_ne (fun e => hl.ne (e.symm ▸ ht)),
    h₂.lt_of_ne (fun e => hr.ne (e ▸ ht.symm))⟩,ht,fun s hh hh' => h ⟨hh,hh'⟩⟩

theorem visit_times (hc : ContinuousOn Γ (Icc 0 1)) (hδ : 0 < δ)
    (hd : δ ≤ dist (Γ 0) (Γ 1)) (j : ℕ) :
    ∃ τ : Fin j → ℝ, (∀ i, τ i ∈ Ioo 0 1) ∧ StrictMono τ ∧
      ∀ i l, i ≠ l → δ/(j+1) ≤ ‖Γ (τ i) - Γ (τ l)‖ := by
  let η : ℝ := δ/(j+1)
  have hη : 0 < η := by unfold η; positivity
  let F := fun s => dist (Γ s) (Γ 0)
  let d := fun i : Fin j => ((i:ℝ)+1)*η
  have hF : ContinuousOn F (Icc 0 1) := continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have h₀ : F 0 = 0 := dist_self _
  have h₁ : δ ≤ F 1 := hd.trans_eq (dist_comm _ _)
  have ha (i : Fin j) : F 0 < d i := by rw [h₀]; unfold d; positivity
  have hb (i : Fin j) : d i < F 1 := by
    have hi : ((i:ℕ):ℝ) < j := by exact_mod_cast i.isLt
    refine lt_of_lt_of_le (lt_of_lt_of_eq (mul_lt_mul_of_pos_right
      (add_lt_add_left hi (1:ℝ)) hη) ?_) h₁
    unfold η
    field_simp
  choose τ ht he h using fun i => first_level hF (ha i) (hb i)
  have hi {i l : Fin j} (hil : i < l) : F (τ i) + η ≤ F (τ l) := by
    rw [he,he]
    have hli : (i:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (show (i:ℕ)+1 ≤ (l:ℕ) from hil)
    unfold d
    linarith only [mul_le_mul_of_nonneg_right hli hη.le]
  refine ⟨τ,ht,?_,?_⟩
  · intro i l hil
    have hh : d i < F (τ l) := by rw [← he]; linarith only [hi hil,hη]
    have H := (ht l).1.le
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc H
      (hF.mono (Icc_subset_Icc le_rfl (ht l).2.le)) (show d i ∈ Icc (F 0) (F (τ l)) from
        ⟨(ha i).le,hh.le⟩)
    exact (h i s ⟨hs.1,hs.2.trans (ht l).2.le⟩ hs').trans_lt
      (hs.2.lt_of_ne (fun e => hh.ne (e ▸ hs'.symm)))
  intro i l hil
  rw [← dist_eq_norm]
  have hv := abs_dist_sub_le (Γ (τ i)) (Γ (τ l)) (Γ 0)
  change |F (τ i)-F (τ l)| ≤ _ at hv
  rcases lt_or_gt_of_ne hil with h|h
  · exact (show η ≤ _ by linarith only [hi h,(abs_le.mp hv).1])
  exact (show η ≤ _ by linarith only [hi h,(abs_le.mp hv).2])

end HeatRigidity
