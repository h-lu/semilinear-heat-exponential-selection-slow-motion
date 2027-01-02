module

public import RigidityProof.DepthCut

/-!
## Prefix and middle estimates, including a signed exponential lower bound
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {W ψ : H g → ℝ} {b x : H g} {s S T h R G : ℝ}
  {y : Path g} {u : Input g} {d f : ℝ → ℝ}

theorem depth_abstract (hp : Model P) (hk : 8 ≤ k)
    (hy : Segment P u y (T-S) T) (hh : h ∈ Icc 0 S)
    (hd : Primitive 0 S d (fun r => -f r))
    (hf : ∀ r ∈ Icc 0 S, graphFlux P y u (T-r) ≤ f r)
    (h₀ : d 0 ≤ G + mass P k)
    (he : ∀ r ∈ Icc 0 S, d r ≤ G + mass P k * (f r + memory P y u (T-r) T)) :
    d h ≤ G + 2*mass P k*Real.exp (-(depthRate P k*h)) := by
  have hS := hh.1.trans hh.2
  apply integrate_depth hd (memory_primitive hS (hy.integrable hp)) hh
    (fun _ _ => memory_nonneg ..) _ h₀ _ _ (min_le_left _ _) (depthRate_pos hp hk)
    (speed_budget hp hk).1 (speed_budget hp hk).2 (mass_one hp hk)
  · filter_upwards [dt_ae_closed 0 S] with r hr
    exact ⟨(pairDistSq_nonneg ..).trans (hf r hr),hf r hr⟩
  · simp [memory,dt_same]
  filter_upwards [dt_ae_closed 0 S] with r hr using he r hr

theorem prefix_depth (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (ho : Optimal P T b u y) (hb : b ∈ wells P) (hh : h ∈ Icc 0 T) :
    dissipation P y u 0 (T-h) ≤ (k:ℝ)*(excessValue P b T - ψ b) +
      2*mass P k*Real.exp (-(depthRate P k*h)) := by
  have hT := ho.1.1
  have hz := segment_zero hp ho.1 (right_mem_Icc.mpr hT)
  refine depth_abstract hp hk (by simpa using hz) hh
    (right_dissipation hp hz (by linarith)) (fun _ _ => le_rfl) ?_ ?_
  · rw [sub_zero]
    exact depth_total hp hm hw hk hc hψ ho (left_mem_Icc.mpr hT) (capped_from_well hp ho hb)
      hb (steady_anchor ho.1 ψ)
  intro r hr
  exact prefix_cut hp hm hw hk hc hψ ho hb ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩

theorem central_depth (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) (ho : Optimal P T x u y)
    (hs : 0 ≤ s) (hy : Capped P u y s T) (hh : h ∈ Icc 0 ((T-s)/2)) :
    dissipation P y u (s+h) (T-h) ≤ (k:ℝ)*(excessValue P x T - W x) +
      2*mass P k*Real.exp (-(depthRate P k*h)) := by
  have ht : s ≤ T := by linarith only [hh.1,hh.2]
  have hz : Segment P u y s T := ho.1.part hp.geometry hs ht le_rfl
  have ht' := hz.part hp.geometry (by linarith : s ≤ T-(T-s)/2) (by linarith : T-(T-s)/2 ≤ T)
    le_rfl
  refine depth_abstract hp hk ht' hh (central_dissipation hp hz (by linarith))
    (fun _ _ => le_add_of_nonneg_left (pairDistSq_nonneg ..)) ?_ ?_
  · rw [add_zero,sub_zero]
    obtain ⟨b,hb⟩ := hp.wells_nonempty
    exact depth_total hp hm hw hk hc (fun _ _ => le_rfl) ho ⟨hs,ht⟩ hy hb
      (value_anchor hp hm hw ho.1 ⟨hs,ht⟩ (hy.1 _ (left_mem_Icc.mpr ht)) hb)
  intro r hr
  exact central_cut hp hm hw hk hc ho (add_nonneg hs hr.1) (by linarith only [hr.2])
    (sub_le_self _ hr.1) (hy.part (le_add_of_nonneg_right hr.1) le_rfl)

theorem delay_nonneg (g : Geometry) (R : ℝ) : 0 ≤ delay g R := by unfold delay; positivity

theorem middle_depth (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) (ho : Optimal P T x u y)
    (hx : x ∈ initialBall g R) (hh : h ∈ Icc 0 ((T-delay g R)/2)) :
    dissipation P y u (delay g R+h) (T-h) ≤ (k:ℝ)*(excessValue P x T - W x) +
      2*mass P k*Real.exp (-(depthRate P k*h)) :=
  central_depth hp hm hw hk hc ho (delay_nonneg ..)
    (capped_after_delay hp ho hx (by linarith only [hh.1,hh.2])) hh

theorem middle_lower (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) (hx : x ∈ initialBall g R)
    (hT : delay g R ≤ T) :
    W x - excessValue P x T ≤
      (2*mass P k/(k:ℝ)*Real.exp (speed P k*delay g R)) * Real.exp (-speed P k*T) := by
  obtain ⟨u,y,ho,_⟩ := hp.optimal_exists ((delay_nonneg g R).trans hT) x
  have hh := (dissipation_nonneg ..).trans (middle_depth hp hm hw hk hc ho hx
    (right_mem_Icc.mpr (div_nonneg (sub_nonneg.mpr hT) (by norm_num))))
  rw [depthRate_eq,show -(2*speed P k*((T-delay g R)/2)) =
    speed P k*delay g R + -speed P k*T by ring,Real.exp_add] at hh
  rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ (positive_index hk)]
  linarith only [hh]

end HeatRigidity
