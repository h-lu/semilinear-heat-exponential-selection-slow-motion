module

public import RigidityProof.TraceWindow

/-!
## A common exponential estimate for two-sided and terminal margins
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {S T t K μ : ℝ} {b x : H g} {u : Input g} {y p : Path g}
  {w : Representative g} {δ : ℝ → ℝ}

/-- Time available for relaxation. In the one-sided case the start is the label. -/
structure Margin (T : ℝ) (x b : H g) (δ : ℝ → ℝ) : Prop where
  left : ∀ t ∈ Icc 0 T, δ t ≤ t ∨ x = b
  right : ∀ t ∈ Icc 0 T, δ t ≤ T-t
  step : ∀ t r, δ t - |r-t| ≤ δ r

theorem Margin.both (T : ℝ) (x b : H g) : Margin T x b (fun t => min t (T-t)) := by
  refine ⟨fun _ _ => Or.inl (min_le_left _ _),fun _ _ => min_le_right _ _,?_⟩
  intro t r
  exact le_min (by linarith only [min_le_left t (T-t),neg_le_abs (r-t)])
    (by linarith only [min_le_right t (T-t),le_abs_self (r-t)])

theorem Margin.terminal (T : ℝ) (b : H g) : Margin T b b (fun t => T-t) :=
  ⟨fun _ _ => Or.inr rfl,fun _ _ => le_rfl,fun t r => by linarith only [le_abs_self (r-t)]⟩

def NearLabel (K μ T : ℝ) (δ : ℝ → ℝ) (y : Path g) (b : H g) : Prop :=
  ∀ t ∈ Icc 0 T, 1 ≤ δ t → ‖y t-b‖ ≤ K*Real.exp (-μ*(δ t-1))

theorem Margin.window (hm : Margin T x b δ) (h : NearLabel K μ T δ y b)
    (hk : 0 < K) (hμ : 0 < μ) (ht : t ∈ Icc 0 T) (hl : 4 ≤ δ t) :
    ∀ r ∈ Icc (spanStart t) (t+1+δ t/2),
      ‖y r-b‖ ≤ K*Real.exp (2*μ)*Real.exp (-(μ/2)*δ t) := by
  intro r hr
  have h₀ := hm.right t ht
  have hh : δ t/2-1 ≤ δ r := by
    have he : |r-t| ≤ 1+δ t/2 := abs_le.mpr
      ⟨by linarith only [hl,show t-1 ≤ r from (le_max_right _ _).trans hr.1],
        by linarith only [hr.2]⟩
    linarith only [he,hm.step t r]
  refine (h r ⟨(spanStart_mem ht.1).1.trans hr.1,by linarith only [h₀,hl,hr.2]⟩
    (by linarith)).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hh hμ.le]

theorem margin_error (hp : Model P) (hS : 0 ≤ S) (hk : 0 < K) (hμ : 0 < μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {T x u y p w b δ}, System hp T x u y p S →
      Represents T u p w → b ∈ wells P → Margin T x b δ → NearLabel K μ T δ y b →
      ∀ t ∈ Icc 0 T, traceError P y p w t b ≤ ENNReal.ofReal (C*Real.exp (-c*δ t)) := by
  obtain ⟨A,hA,ha⟩ := trace_coarse hp hS
  obtain ⟨B,hB,hb⟩ := trace_window hp hS
  let c := min (μ/2) (backRate g/2)
  have hc : 0 < c := lt_min (half_pos hμ) (half_pos (backRate_pos hp.geometry))
  let L := K*Real.exp (2*μ)
  have hL : 0 < L := by unfold L; positivity
  let C := max (A*Real.exp (c*4)) (B*(L+1))
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C,c,hC,hc,?_⟩
  intro T x u y p w b δ H hw he hm h t ht
  rcases le_total (δ t) 4 with hl|hl
  · refine (ha H hw he ht).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right hA.le (Real.one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl hc.le]))
  have h₀ : 0 ≤ δ t := by linarith
  have hx : 1 ≤ t ∨ x = b := (hm.left _ ht).imp_left fun ht' => by linarith
  have hi := hb H hw he ht hx (d := δ t/2) (by positivity) (by linarith [hm.right _ ht])
    (η := L*Real.exp (-(μ/2)*δ t)) (by positivity) (hm.window h hk hμ ht hl)
  refine hi.trans (ENNReal.ofReal_le_ofReal (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)))
  rw [mul_assoc B,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ hB.le
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) h₀)) hL.le) ?_
  rw [show -backRate g*(δ t/2) = -(backRate g/2)*δ t by ring]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) h₀)

end HeatRigidity
