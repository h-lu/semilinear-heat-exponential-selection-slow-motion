module

public import RigidityProof.PointError

/-!
## Uniform backward control on an interior window
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {S T t s R d η : ℝ} {b x : H g} {u : Input g} {y p : Path g}
  {w : Representative g}

def backRate (g : Geometry) := gap g / 2
theorem backRate_pos (hg : Allowed g) : 0 < backRate g := half_pos (gap_pos hg)

theorem price_window (hp : Model P) (hS : 0 ≤ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T x u y p b s t d η}, System hp T x u y p S → b ∈ wells P →
      0 ≤ s → 0 ≤ d → s+d ≤ t → t ≤ T → 0 ≤ η →
      (∀ r ∈ Icc s t, ‖y r-b‖ ≤ η) →
      ‖p s-steadyPrice P b‖ ≤ C*(η+Real.exp (-backRate g*d)) := by
  have hA : 0 ≤ Pm P := adjointSizes_nonneg hp
  obtain ⟨D,hD,h⟩ := hp.adjoint_energy (max S (cap P)) hA
  let B := S*‖ones g‖ + Pm P
  have hg := gap_pos hp.geometry
  have hB : 0 ≤ B := by unfold B; positivity
  let C := 1+B+D/gap g
  have hC : 1 ≤ C := by unfold C; linarith only [hB,div_nonneg hD hg.le]
  refine ⟨C,hC,?_⟩
  intro T x u y p b s t d η H hb hs hd hst ht hη he
  obtain ⟨_,_,v,l,hv,hq⟩ := H.adj
  obtain ⟨z,hz,hh⟩ := (steadyTriple hp hb).2.1
  have h₀ := (le_add_of_nonneg_right hd).trans hst
  have h₁ := (hv.sub (hz.frozen 0 T)).restrict hs ht
  rw [sub_zero] at h₁
  have h₂ := h₁.primitive.reverse_decay h₀ hp.geometry (M := D*η) (by
    filter_upwards [ae_mono (dt_mono hs ht) hq,h₁.2.2.2,dt_ae_closed s t] with r hr hr' ht'
    exact (h ((H.stateBound _ (Icc_subset_Icc hs ht ht')).mono (le_max_left _ _))
      (well_state_bound hp hb S) (triple_adjoint_bound hp (steadyTriple hp hb)) hr hh hr').trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he r ht') hD) (norm_nonneg _)))
  have h₃ : ‖p t-steadyPrice P b‖ ≤ B :=
    (norm_sub_le _ _).trans (add_le_add (H.adjBound _ ⟨hs.trans h₀,ht⟩).norm_le (well_norms hp hb).1)
  let e := Real.exp (-backRate g*d)
  have h₄ : Real.exp (-gap g*(t-s)) ≤ e^2 := by
    rw [sq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold backRate
    linarith only [mul_le_mul_of_nonneg_left hst hg.le]
  have he' : 0 ≤ e := (Real.exp_pos _).le
  have h₅ : ‖p s-steadyPrice P b‖ ≤ B*e+D/gap g*η := by
    apply le_of_sq_le_sq _ (by positivity)
    refine h₂.trans ((add_le_add (mul_le_mul h₄ (pow_le_pow_left₀ (norm_nonneg _) h₃ 2)
      (sq_nonneg _) (sq_nonneg _)) le_rfl).trans ?_)
    rw [div_mul_eq_mul_div,add_sq (B*e),div_pow,mul_pow B]
    linarith only [show 0 ≤ 2*(B*e)*(D*η/gap g) by positivity]
  refine h₅.trans ?_
  rw [mul_add,add_comm (C*η)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by unfold C; linarith [div_nonneg hD hg.le]) he')
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hη)

theorem local_pair (hp : Model P) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T x u y p b t d η}, System hp T x u y p S → b ∈ wells P →
      t ∈ Icc 0 T → 0 ≤ d → t+1+d ≤ T → 0 ≤ η →
      (∀ r ∈ Icc (spanStart t) (t+1+d), ‖y r-b‖ ≤ η) →
      ∀ r ∈ Icc (spanStart t) (t+1),
        ‖y r-b‖ ≤ C*(η+Real.exp (-backRate g*d)) ∧
        ‖p r-steadyPrice P b‖ ≤ C*(η+Real.exp (-backRate g*d)) := by
  obtain ⟨C,hC,hh⟩ := price_window hp hS
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro T x u y p b t d η H hb ht hd hT hη he r hr
  exact ⟨(he r ⟨hr.1,hr.2.trans (le_add_of_nonneg_right hd)⟩).trans
      ((le_add_of_nonneg_right (Real.exp_pos _).le).trans
        (le_mul_of_one_le_left (by positivity) hC)),
    hh H hb ((spanStart_mem ht.1).1.trans hr.1) hd (add_le_add hr.2 le_rfl) hT hη
      (fun _ hi => he _ ⟨hr.1.trans hi.1,hi.2⟩)⟩

end HeatRigidity
