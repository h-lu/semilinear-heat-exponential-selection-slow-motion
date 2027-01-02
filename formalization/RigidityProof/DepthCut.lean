module

public import RigidityProof.DepthBudget

/-!
## Three-interval estimate with the true price on the reference wells
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {W ψ : H g → ℝ} {b c x : H g} {s t T A J : ℝ}
  {y : Path g} {u : Input g}

theorem depth_cut (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (ho : Optimal P T x u y) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hy : Capped P u y s T) (hb : b ∈ wells P) (ha : Anchor P ψ y u s b A)
    (hd : c ∈ wells P) (hj : ‖y s-b‖^2 + ‖y t-c‖^2 ≤ J) :
    dissipation P y u s t ≤ (k:ℝ)*(excessValue P x T-A) +
      mass P k * (J+memory P y u t T) := by
  have hk' := positive_index hk
  have hh := extended_comparison hp hk hc ho.1 hs hst ht (hy.part le_rfl ht) hb hd
  have hz : Segment P u y t T := ho.1.part hp.geometry (hs.trans hst) ht le_rfl
  have h₃ := hz.charged hp hm hw (hy.part hst le_rfl) hd
  have h₄ := ho.1.action_add hp le_rfl hs (hst.trans ht) le_rfl
  rw [show action P u y 0 T = cost P T u y from rfl,ho.cost_eq,
    ← ho.1.action_add hp hs hst ht le_rfl] at h₄
  have h₅ := memory_nonneg P y u t T
  have h₆ := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hj
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (coeff_bound hp hk).1
    (add_nonneg h₆ h₅)))
  rw [mul_assoc (k:ℝ) (k+L P)]
  apply scaled_le hk
  unfold account charge at hh
  unfold Anchor charge at ha
  unfold charge at h₃
  unfold excessValue
  linarith only [hh,ha,h₃,h₄,hψ c hd,mul_le_mul_of_nonneg_left hj hk'.le,
    mul_le_mul_of_nonneg_left hj (L_pos hp).le,mul_nonneg hk'.le h₅]

theorem flux_label (hp : Model P) (y : Path g) (u : Input g) (t : ℝ) :
    ∃ c ∈ wells P, ‖y t-c‖^2 ≤ graphFlux P y u t := by
  obtain ⟨c,hc,he⟩ := hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (y t)
  refine ⟨c,hc,?_⟩
  rw [← dist_eq_norm,← he]
  exact state_le_pairDistSq hp _ _

theorem prefix_cut (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (ho : Optimal P T b u y) (hb : b ∈ wells P) (ht : t ∈ Icc 0 T) :
    dissipation P y u 0 t ≤ (k:ℝ)*(excessValue P b T-ψ b) +
      mass P k * (graphFlux P y u t+memory P y u t T) := by
  obtain ⟨c,hc',he⟩ := flux_label hp y u t
  exact depth_cut hp hm hw hk hc hψ ho le_rfl ht.1 ht.2 (capped_from_well hp ho hb) hb
    (steady_anchor ho.1 ψ) hc' (by simpa only [ho.1.2.2.2.1,sub_self,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] using he)

theorem central_cut (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) (ho : Optimal P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hy : Capped P u y s T) :
    dissipation P y u s t ≤ (k:ℝ)*(excessValue P x T-W x) +
      mass P k * (graphFlux P y u s+graphFlux P y u t+memory P y u t T) := by
  obtain ⟨b,hb,he⟩ := flux_label hp y u s
  obtain ⟨c,hd,hf⟩ := flux_label hp y u t
  have hs' := hst.trans ht
  exact depth_cut hp hm hw hk hc (fun _ _ => le_rfl) ho hs hst ht hy hb
    (value_anchor hp hm hw ho.1 ⟨hs,hs'⟩ (hy.1 _ (left_mem_Icc.mpr hs')) hb) hd
    (add_le_add he hf)

end HeatRigidity
