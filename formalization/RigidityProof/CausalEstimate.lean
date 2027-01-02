module

public import RigidityProof.PinnedPair

/-!
## Early control of a bounded solution with zero initial state and small forcing
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K C : ℝ} {x p f h v q l j : Path g} {u : Input g}
  {b r : H g} {J : Linearized P b r} {hg : Allowed g} {hp : Model P}

open Axis Hamilton

theorem weights (hp : Model P) : ∃ K : ℝ, 0 ≤ K ∧ ∀ b, ∀ hb : b ∈ wells P,
    ‖(jet hp b hb).M‖ ≤ K := by
  obtain ⟨K,hk⟩ := hp.wells_compact.exists_bound_of_continuousOn (coeff_cont hp)
  refine ⟨|K|,abs_nonneg _,fun b hb => ?_⟩
  have hi := hk b hb
  rw [coeff,dite_eq_left hb,Prod.norm_def] at hi
  exact (le_max_right _ _).trans (hi.trans (le_abs_self _))

theorem causal (hp : Model P) (hm : rho P = m P) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L₀ D : ℝ, 1 ≤ L₀ ∧ 0 < D ∧ ∀ {L R : ℝ} {b : H g} {x p : Path g} (hb : b ∈ wells P),
      L₀ ≤ L → 2*L ≤ R → R ≤ L^(2*multiplicity P+1) →
      Approx hp.geometry (jet hp b hb) R A x p →
      (∀ t ∈ Icc 0 L, ‖x t‖^2 ≤ D * (L^multiplicity P)^2/R) ∧
      (∫ t, ‖p t‖^2 ∂dt 0 L) ≤ D * (L^multiplicity P)^2/R := by
  let n := multiplicity P
  obtain ⟨B,hB,he⟩ := pin_pair hp (2*n) hA
  obtain ⟨K,hK,hk⟩ := weights hp
  obtain ⟨L₀,C,hL₀,hC,hc⟩ := polynomial_line hp
  let μ := Real.exp ((n:ℝ)+1)^4
  have hμ : 0 < μ := by unfold μ; positivity
  have hd := residualFactor_pos g hK
  refine ⟨L₀,4*(2*μ*C+1)*residualFactor g K*B,hL₀,by positivity,?_⟩
  intro L R b x p hb hl hr hu ha
  have h₁ := hL₀.trans hl
  have hL := zero_lt_one.trans_le h₁
  have hR : L ≤ R := by linarith
  have hR' := hL.trans_le hR
  obtain ⟨X,Y,u,f,h,d,hd',hx,hy⟩ := he hb hL (h₁.trans hR) hR hu ha
  have h₀ : X 0 = 0 := by
    rw [hx (left_mem_Icc.mpr hR'.le),mult,ha.initial,smul_zero]
  have h₃ := d.residual hp hm (steadyTriple hp hb) (hk b hb) hd'
  obtain ⟨σ,hσ,hσ'⟩ := hc L hl b hb
  have hi : 2*μ*(C*(L^n)^2)+1 ≤ (2*μ*C+1)*(L^n)^2 := by
    linarith only [show 1 ≤ (L^n)^2 from one_le_pow₀ (one_le_pow₀ h₁)]
  have hj := mul_le_mul hi h₃
    (integral_nonneg fun _ => pairSq_nonneg ..) (by positivity)
  have hm' : μ*(C*(L^n)^2) ≤ 2*μ*(C*(L^n)^2)+1 := by
    linarith only [show 0 ≤ μ*(C*(L^n)^2) by positivity]
  constructor
  · intro t ht
    have h₂ := d.trace_bound hp hσ' (by positivity) hL hR hσ h₀ ht
    exact (unpin hL hr hx ht).trans ((mul_le_mul_of_nonneg_left
      (h₂.trans hj) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold n; ring))
  have h₂ := d.initial_mass hσ' (by positivity) hL hR hσ
  have hh := (h₂.trans (mul_le_mul_of_nonneg_right hm'
    (integral_nonneg fun _ => pairSq_nonneg ..))).trans hj
  have hi' := (pair_integrable (dt_memLp d.cont.1 2) (dt_memLp d.cont.2 2)).mono_measure
    (dt_mono (neg_nonpos.mpr hL.le) hR)
  obtain ⟨f',h',ha',_⟩ := ha.eq
  have hj' := integral_mono_ae
    ((norm_sq_integrable (dt_memLp ha'.cont.2 2)).mono_measure (dt_mono le_rfl hR))
    (hi'.const_mul 4) ((dt_ae_closed 0 L).mono fun t ht =>
      (unpin hL hr hy ht).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg ‖X t‖)) (by norm_num)))
  rw [integral_const_mul] at hj'
  exact hj'.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by unfold n; ring))

end Variation

end HeatRigidity
