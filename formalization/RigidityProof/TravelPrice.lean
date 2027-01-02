module

public import RigidityProof.ContactRoutes

/-!
## Work estimate for a constant steady input from an arbitrary trace

The initial perturbation need not be zero. Keeping the terminal pairing
in the trace argument of HeatProof.FirstVariation permits concatenation.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {b c x : H g} {y : Path g} {T : ℝ}

theorem travel_price (hp : Model P) (hb : b ∈ wells P)
    (hy : Heat P T x (fun _ => steadyInput P b) y)
    (hr : ∀ r ∈ Icc 0 T, BoundedBy (y r) (Yc P)) :
    cost P T (fun _ => steadyInput P b) y - m P*T ≤
      ⟪steadyPrice P b,x-b⟫_ℝ - ⟪steadyPrice P b,y T-b⟫_ℝ + remainder P * ‖x-b‖^2 := by
  let p := steadyPrice P b
  let a := steadyInput P b
  let v : Input g := fun _ => a
  let z : Path g := fun _ => b
  have hz : Heat P T b v z := (steadyInput_mem hb).1.heat hp.geometry hy.1
  have ht := steadyTriple hp hb
  have hs : BoundedBy p (Pc P) := (triple_adjoint_bound hp ht).mono (Pm_le hp)
  have hc : BoundedBy b (Yc P) := (inCap_bound (well_in_cap hp hb)).mono (cap_le_Yc hp)
  obtain ⟨l,hl,he⟩ := ht.2.1
  have he' : ∀ᵐ ξ ∂dx g, -(0:H g) ξ - l ξ + deriv P.f (b ξ) * p ξ = source P b ξ := by
    filter_upwards [he,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h h'
    simpa only [h',Pi.zero_apply,neg_zero,zero_sub] using h
  have cw := hy.2.2.1.sub hz.2.2.1
  have cp : ContinuousOn (fun _ => p) (Icc 0 T) := continuousOn_const
  have h₁ := (norm_sq_integrable (dt_memLp cw 2)).const_mul (D P/2)
  have h₂ := (hy.running_integrable hp).sub (hz.running_integrable hp)
  have hi := h₁.sub h₂
  have hI := closed_trace_bound (q := fun r => ⟪p,(y-z) r⟫_ℝ) (cp.inner cw) hi hy.1
    (fun s h₀ ht' => by
      obtain ⟨w,H₀,B,J,hw,hh⟩ := hy.variation hz hp h₀ ht'
      have hμ := dt_mono h₀.le (le_refl T)
      rw [hw.primitive.2 _ (right_mem_Icc.mpr ht'.le),inner_add_right,add_sub_cancel_left,
        ← integral_inner hw.primitive.1]
      refine integral_mono_ae (dt_inner_integrable ((dt_memLp cp 2).mono_measure hμ)
        hw.1) (hi.mono_measure hμ) ?_
      filter_upwards [hw.2.2.2,hh,ae_mono hμ (dt_ae_closed 0 T)] with r hw' h hr'
      rw [h.2.2]
      have hp' := gradient_point hp (taylor hp) a a hc (hr _ hr') h.2.1 h.1 hs he' hl hw'
      have eq : P.β/2 + Pc P*(M₂ P/2) = D P/2 := by
        change _ = (P.β+Pc P*M₂ P)/2
        ring
      simpa only [v,z,a,Pi.sub_apply,inner_zero_left,sub_self,inner_zero_right,norm_zero,ne_eq,
        OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero,zero_add,eq]
        using! hp')
  rw [integral_sub' h₁ h₂,integral_const_mul,integral_sub' (hy.running_integrable hp)
    (hz.running_integrable hp)] at hI
  have heq : cost P T v z = m P*T := by
    rw [show cost P T v z = T * running P b a from cost_constant P b a hy.1,
      ((mem_optima_iff hp).mp ht.1).2,mul_comm]
  have hj : D P/2 * (∫ r, ‖y r-z r‖^2 ∂dt 0 T) ≤ remainder P*‖x-b‖^2 :=
    (mul_le_mul_of_nonneg_left (replay_integral hp hy hz) (half_pos (D_pos hp)).le).trans_eq
      (by unfold remainder; ring)
  change ⟪p,y T-b⟫_ℝ - ⟪p,y 0-b⟫_ℝ ≤ D P/2 * (∫ r, ‖y r-z r‖^2 ∂dt 0 T) -
    (cost P T (fun _ => steadyInput P b) y - cost P T v z) at hI
  rw [heq,hy.2.2.2.1] at hI
  dsimp [p] at hI
  linarith only [hI,hj]

end HeatRigidity
