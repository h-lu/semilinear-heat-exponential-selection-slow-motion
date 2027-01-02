module

public import RigidityProof.DifferenceSup

/-!
## Lifting a local pair estimate to the three spatial norms
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {S T t R M : ℝ} {b x : H g} {u : Input g} {y p : Path g}
  {w : Representative g}

def traceError (P : Problem g) (y p : Path g) (w : Representative g) (t : ℝ) (b : H g) :=
  tripleError (y t) (p t) (w t) b (steadyInput P b) (steadyPrice P b)

theorem point_error (hp : Model P) (hw : Represents T u p w)
    (hb : b ∈ wells P) (ht : t ∈ Icc 0 T) (hR : 0 ≤ R)
    (hy : BoundedBy (y t-b) R) (ha : BoundedBy (p t-steadyPrice P b) R) :
    traceError P y p w t b ≤ ENNReal.ofReal (3*R) := by
  obtain ⟨a,q,hq,he⟩ := hw.part_residence (μ := 1) (y := y) hp.geometry (steadyTriple hp hb)
    (div_nonneg hR (by norm_num : (0:ℝ) ≤ 2)) ht.1 ht.2 (fun s hs => by
      rw [le_antisymm hs.2 hs.1,show layers (R/2) 1 t t t = R by simp [layers]; ring]
      exact ⟨hy,ha⟩)
  have hh := he t ⟨le_rfl,le_rfl⟩
  rw [show layers (3*(R/2)) 1 t t t = 3*R by simp [layers]; ring] at hh
  unfold traceError
  rw [steadyInput_eq hp hq.1,steadyPrice_eq hp hq.2.1]
  exact hh

def spanStart (t : ℝ) := max 0 (t-1)

theorem spanStart_mem (ht : 0 ≤ t) : spanStart t ∈ Icc 0 t :=
  ⟨le_max_left _ _,max_le ht (sub_le_self _ zero_le_one)⟩

theorem state_sup {hp : Model P} (hs : System hp T x u y p S) (hb : b ∈ wells P)
    (ht : t ∈ Icc 0 T) (h : 1 ≤ t ∨ x = b) (hR : 0 ≤ R)
    (hy : ‖y (spanStart t)-b‖ ≤ R)
    (ha : ∀ r ∈ Icc (spanStart t) t, ‖p r-steadyPrice P b‖ ≤ R) :
    BoundedBy (y t-b) (smoothSize g R R) := by
  have h₀ := spanStart_mem ht.1
  have hu : ∀ᵐ r ∂dt (spanStart t) t, ‖u r-steadyInput P b‖ ≤ R := by
    filter_upwards [ae_mono (dt_mono h₀.1 ht.2) hs.input,dt_ae_closed (spanStart t) t] with r hr hr'
    exact (feedback_le hp hb hr).trans (ha r hr')
  by_cases hl : 1 ≤ t
  · have he : t-spanStart t = 1 := by
      rw [spanStart,max_eq_right (sub_nonneg.mpr hl)]; ring
    have hz := hs.state.part hp.geometry h₀.1 h₀.2 ht.2
    have hv := (dt_offset_zero _ _).quasiMeasurePreserving.ae hu
    rw [he] at hz hv
    have hi := difference_unit hp hz ((steadyInput_mem hb).1.heat hp.geometry zero_le_one)
      hy hv hR
    simpa only [offset,show spanStart t+1 = t by linarith] using hi
  have hxb := h.resolve_left hl
  rw [spanStart,max_eq_left (sub_nonpos.mpr (le_of_not_ge hl))] at hu
  have hz := hs.state.restrict hp.geometry ht.1 ht.2
  rw [hxb] at hz
  refine (difference_short hp hz ((steadyInput_mem hb).1.heat hp.geometry ht.1)
    (le_of_not_ge hl) hu hR).mono ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hR le_rfl) (nashFactor_pos g).le

theorem well_state_bound (hp : Model P) (hb : b ∈ wells P) (S : ℝ) :
    BoundedBy b (max S (cap P)) :=
  (inCap_bound (well_in_cap hp hb)).mono (le_max_right _ _)

theorem price_sup (hp : Model P) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T x u y p b t R}, System hp T x u y p S → b ∈ wells P →
      0 ≤ t → t+1 ≤ T → 0 ≤ R →
      (∀ r ∈ Icc t (t+1), ‖y r-b‖ ≤ R ∧ ‖p r-steadyPrice P b‖ ≤ R) →
      BoundedBy (p t-steadyPrice P b) (smoothSize g R (C*R)) := by
  obtain ⟨A,B,h⟩ := hp.adjoint_lipschitz (max S (cap P)) (Pm P)
  let C := Real.sqrt (2*(A^2+B^2))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C,hC,?_⟩
  intro T x u y p b t R hs hb ht hT hR he
  obtain ⟨_,_,v,l,hv,hq⟩ := hs.adj
  obtain ⟨z,hz,hh⟩ := (steadyTriple hp hb).2.1
  have hz' : ∀ᵐ ξ ∂dx g, -(0:H g) ξ - z ξ + deriv P.f (b ξ) * steadyPrice P b ξ =
      source P b ξ := by
    filter_upwards [hh,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h h'
    simpa only [h',Pi.zero_apply,neg_zero,zero_sub] using h
  have hd := ((hv.sub (hz.frozen 0 T)).restrict ht hT)
  refine hd.unit_back hp.geometry (by ring) (he _ (right_mem_Icc.mpr (le_add_of_nonneg_right
    zero_le_one))).2 ?_ (mul_nonneg hC hR)
  filter_upwards [ae_mono (dt_mono ht hT) hq,dt_ae_closed t (t+1)] with r hr hr'
  have hi := h ((hs.stateBound _ (Icc_subset_Icc ht hT hr')).mono (le_max_left _ _))
    (well_state_bound hp hb S) (triple_adjoint_bound hp (steadyTriple hp hb)) hr hz'
  apply le_of_sq_le_sq _ (mul_nonneg hC hR)
  refine hi.trans ?_
  unfold C
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he r hr').1 2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he r hr').2 2) (sq_nonneg _)))
    (by norm_num)

end HeatRigidity
