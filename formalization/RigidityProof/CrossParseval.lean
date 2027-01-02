module

public import RigidityProof.ModeDefect

/-!
## Polarizing the verified Parseval identity for time-dependent spatial fields
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K : ℝ} {f g₀ p q : ℝ → ℝ}

structure Matched (s T : ℝ) (f g : ℝ → ℝ) : Prop where
  freq : Integrable f
  time : Integrable g (dt s T)
  eq : (∫ η, f η) = ∫ r, g r ∂dt s T

theorem Matched.sub (h : Matched s T f g₀) (h' : Matched s T p q) :
    Matched s T (fun t => f t-p t) (fun t => g₀ t-q t) := by
  refine ⟨h.freq.sub h'.freq,h.time.sub h'.time,?_⟩
  rw [integral_sub h.freq h'.freq,integral_sub h.time h'.time,h.eq,h'.eq]

theorem Matched.add (h : Matched s T f g₀) (h' : Matched s T p q) :
    Matched s T (fun t => f t+p t) (fun t => g₀ t+q t) := by
  refine ⟨h.freq.add h'.freq,h.time.add h'.time,?_⟩
  rw [integral_add h.freq h'.freq,integral_add h.time h'.time,h.eq,h'.eq]

theorem Matched.mul (h : Matched s T f g₀) (c : ℝ) :
    Matched s T (fun t => c*f t) (fun t => c*g₀ t) := by
  refine ⟨h.freq.const_mul _,h.time.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,h.eq]

theorem Matched.le (h : Matched s T f g₀) (h' : Matched s T p q)
    (he : ∀ η, f η ≤ p η) :
    (∫ r, g₀ r ∂dt s T) ≤ ∫ r, q r ∂dt s T := by
  rw [← h.eq,← h'.eq]
  exact integral_mono h.freq h'.freq he

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {x y : ℝ → Lp ℝ 2 μ}

theorem matched_band (hx : MemLp x 2 (dt s T)) :
    Matched s T (band s T x) (fun r => ‖x r‖^2) :=
  ⟨(parseval hx).1,norm_sq_integrable hx,(parseval hx).2⟩

def cross (s T : ℝ) (x y : ℝ → Lp ℝ 2 μ) (η : ℝ) :=
  ⟪moment s T (cw (2*Real.pi*η)) x,moment s T (cw (2*Real.pi*η)) y⟫_ℝ +
  ⟪moment s T (sw (2*Real.pi*η)) x,moment s T (sw (2*Real.pi*η)) y⟫_ℝ

theorem matched_cross (hx : MemLp x 2 (dt s T)) (hy : MemLp y 2 (dt s T)) :
    Matched s T (cross s T x y) (fun r => ⟪x r,y r⟫_ℝ) := by
  have h := ((((matched_band (hx.add hy)).sub (matched_band hx)).sub (matched_band hy))).mul (1/2)
  convert h using 1
  · funext η
    simp only [cross,band,show x+y = (fun t => x t+y t) from rfl,moment_add (cw_cont _) hx hy,
      moment_add (sw_cont _) hx hy,norm_add_sq_real]
    ring
  funext r
  rw [Pi.add_apply,norm_add_sq_real]
  ring

end Variation

end HeatRigidity
