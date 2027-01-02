module

public import RigidityProof.SharpPotential

/-!
## The explicit adjoint and input caps on suffixes of actual optimizers
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T R S M s : ℝ} {x : H g} {y p : Path g} {u : Input g}

namespace Bounds

theorem ones_norm (g : Geometry) : ‖ones g‖ = vΩ g := by
  apply (sq_eq_sq₀ (norm_nonneg _) (vΩ_nonneg g)).mp
  rw [norm_sq_L2,vΩ,Real.sq_sqrt (by positivity)]
  have h : (fun ξ => ‖ones g ξ‖ ^ 2) =ᵐ[dx g] fun _ => (1:ℝ) := by
    filter_upwards [ones_ae (g := g)] with ξ he
    simp [he]
  rw [integral_congr_ae h,integral_const,smul_eq_mul,mul_one]

theorem target_norm (hp : Model P) : ‖target hp‖ = Z₀ P := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Z₀_nonneg P)).mp
  rw [norm_sq_L2,Z₀,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  apply integral_congr_ae
  filter_upwards [target_ae hp] with ξ he
  simp only [he,Real.norm_eq_abs,sq_abs]

theorem state_norm (hx : BoundedBy x R) : ‖x‖ ≤ vΩ g * R := by
  rw [mul_comm,← ones_norm]
  exact hx.norm_le

theorem actuator_norm (hg : Allowed g) (hx : BoundedBy x R) (hr : 0 ≤ R) :
    ‖cut (du_le_dx hg) x‖ ≤ vω g * R := by
  apply le_of_sq_le_sq _ (mul_nonneg (vω_nonneg _) hr)
  rw [norm_sq_L2,mul_pow,vω,Real.sq_sqrt (by positivity),← smul_eq_mul,← integral_const]
  apply integral_mono_ae (norm_sq_integrable (Lp.memLp _)) (integrable_const _)
  filter_upwards [ae_mono (du_le_dx hg) hx,cut_ae (du_le_dx hg) x] with ξ h he
  rw [he,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem source_norm (hp : Model P) (hx : ‖x‖ ≤ S) :
    ‖sourceField hp x‖ ≤ P.β * (S + Z₀ P) := by
  rw [sourceField,norm_smul,Real.norm_eq_abs,abs_of_pos hp.beta_pos,LinearIsometry.norm_map,
    ← target_norm hp]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_left ((observe_le x).trans hx) _)) hp.beta_pos.le

def adjCap (P : Problem g) (S : ℝ) := P.β * H₀ g * (S + Z₀ P)

theorem adjCap_nonneg (hp : Model P) (hS : 0 ≤ S) : 0 ≤ adjCap P S :=
  mul_nonneg (mul_nonneg hp.beta_pos.le (H₀_nonneg _)) (add_nonneg hS (Z₀_nonneg _))

theorem adjoint_cap (hp : Model P) (ha : Adjoint P T y p) (hc : ContinuousOn y (Icc 0 T))
    (hs : s ∈ Icc 0 T) (hS : 0 ≤ S) (hy : ∀ r ∈ Icc s T, ‖y r‖ ≤ S) :
    BoundedBy (p s) (adjCap P S) := by
  obtain ⟨_,h₀,v,l,hd,he⟩ := ha
  have ht := sub_nonneg.mpr hs.2
  have hl := sub_le_self T hs.1
  have hh := hd.reverse_full.restrict (le_refl 0) hl
  have hw := dt_memLp ((sourceField_cont hp).comp_continuousOn
    ((backwards_cont hc).mono (Icc_subset_Icc le_rfl hl))) 2
  have hr {r : ℝ} (h : r ∈ Icc 0 (T-s)) : T-r ∈ Icc s T :=
    ⟨by linarith only [h.2],sub_le_self _ h.1⟩
  have hu := potential_bound hp.geometry ht hh (by simp [backwards,h₀]) hw
    (mul_nonneg hp.beta_pos.le (add_nonneg hS (Z₀_nonneg _))) (by
      filter_upwards [dt_ae_closed 0 (T-s)] with r h using source_norm hp (hy _ (hr h)))
    (by
      filter_upwards [ae_mono (dt_mono (le_refl 0) hl)
        ((backwards_whole T).quasiMeasurePreserving.ae he)] with r h
      filter_upwards [h,sourceField_ae hp (y (T-r)),Lp.coeFn_neg (v (T-r))] with ξ h₁ h₂ h₃
      exact ⟨_,hp.mono.deriv_nonneg (x := y (T-r) ξ),by
        simpa only [Pi.neg_apply,Function.comp_apply,backwards,h₃,h₂] using h₁⟩)
  simp only [backwards,sub_sub_cancel] at hu
  rw [adjCap,mul_comm P.β,mul_assoc]
  exact hu

theorem system_input {hp : Model P} (h : System hp T x u y p R)
    (hs : s ∈ Icc 0 T) (hS : 0 ≤ S) (hy : ∀ r ∈ Icc s T, ‖y r‖ ≤ S) :
    ∀ᵐ r ∂dt s T, ‖u r‖ ≤ vω g * adjCap P S := by
  filter_upwards [ae_mono (dt_mono hs.1 (le_refl T)) h.input,dt_ae_closed s T] with r he hr
  rw [he,norm_neg]
  exact actuator_norm hp.geometry (adjoint_cap hp h.adj h.state.2.2.1 ⟨hs.1.trans hr.1,hr.2⟩ hS
    (fun _ ht => hy _ ⟨hr.1.trans ht.1,ht.2⟩)) (adjCap_nonneg hp hS)

theorem optimal_input (hp : Model P) (ho : Optimal P T x u y)
    (hx : BoundedBy x R) (hR : 0 ≤ R) (hs : s ∈ Icc 0 T)
    (hy : ∀ r ∈ Icc s T, ‖y r‖ ≤ Y P S) :
    ∀ᵐ r ∂dt s T, ‖u r‖ ≤ U₀ P S := by
  obtain ⟨_,_,hh⟩ := hp.optimal_system hR
  obtain ⟨_,h⟩ := hh hx ho
  have hi := system_input h hs (Y_nonneg P S) hy
  simpa only [adjCap,U₀,mul_assoc] using hi

end Bounds

end HeatRigidity
