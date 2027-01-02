module

public import RigidityProof.CompactLink

/-!
## Terminal contact along optimizers from a steady start
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {r T s t ε : ℝ} {x b c : H g} {u : Input g} {y : Path g}
  {W ψ : H g → ℝ}

theorem prefix_near (hp : Model P) (hx : x ∈ wells P)
    (hy : Heat P T x u y) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Metric.infDist (y s) (wells P) ≤ 2*Cs P*Real.sqrt (dissipation P y u 0 t) := by
  have hc := Cs_pos hp
  rcases le_total s 1 with h|h
  · have hi := short_motion hp (hy.restrict hp.geometry hs (hst.trans ht)) hx (by linarith only [h])
    rw [sub_self,norm_zero,zero_add] at hi
    apply (Metric.infDist_le_dist_of_mem hx).trans
    rw [dist_eq_norm]
    exact hi.trans (mul_le_mul (by linarith only [hc])
      (Real.sqrt_le_sqrt (dissipation_mono hp hy le_rfl le_rfl hst ht)) (Real.sqrt_nonneg _)
      (by positivity))
  have hw : Segment P u y (s-1) s :=
    hy.part hp.geometry (sub_nonneg.mpr h) (by linarith) (hst.trans ht)
  exact (hw.near hp).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (dissipation_mono hp hy le_rfl (sub_nonneg.mpr h) hst ht)) (by positivity))

theorem prefix_link (hp : Model P) (hk : 8 ≤ k) (hx : x ∈ wells P)
    (hy : Heat P T x u y) (hr : 2 ≤ r) (ht : 3*r ≤ T)
    (hd : dissipation P y u 0 (T-r) ≤ 3*mass P k*Real.exp (-(depthRate P k*r)))
    (hc : RightAt P k T r y c) (he : reach P k * Real.exp (-speed P k*r) ≤ ε) :
    Link (wells P) x c ε := by
  have h₀ : 0 ≤ r := by linarith only [hr]
  have hi : T-r ∈ Icc 0 T := ⟨by linarith only [hr,ht],sub_le_self T h₀⟩
  refine ⟨y '' Icc 0 (T-r),isPreconnected_Icc.image y
    (hy.2.2.1.mono (Icc_subset_Icc le_rfl hi.2)),⟨0,left_mem_Icc.mpr hi.1,hy.2.2.2.1⟩,?_,
    y (T-r),⟨_,right_mem_Icc.mpr hi.1,rfl⟩,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    have hh := prefix_near hp hx hy hs.1 hs.2 hi.2
    have hj := (jump_decay hp hk hd).trans ((mul_le_mul_of_nonneg_right
      (show jump P k ≤ reach P k by linarith only [step_base hp hk,jump_pos hp hk])
        (Real.exp_pos _).le).trans he)
    linarith only [hh,hj,mul_nonneg (Cs_pos hp).le
      (Real.sqrt_nonneg (dissipation P y u 0 (T-r)))]
  rw [dist_eq_norm]
  exact (hc.last h₀).trans he

theorem near_contact (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (hx : x ∈ wells P) (he : ψ x = W x) (hε : 0 < ε) :
    ∃ c ∈ wells P, Link (wells P) x c ε ∧ exitPrice P k c - ψ c ≤ ε := by
  have ht := (exp_neg_tendsto (speed_pos hp hk)).const_mul (reach P k)
  rw [mul_zero] at ht
  obtain ⟨r,hr,hr',hr''⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((ht.eventually_le_const hε).and ((rightError_tendsto hp hk).eventually_le_const
      (half_pos hε)))).exists
  have hl := (value_tendsto hm hw x).sub_const (ψ x)
  rw [he,sub_self] at hl
  have hm' := hl.const_mul (k:ℝ)
  rw [mul_zero] at hm'
  have hj := mul_pos (zero_lt_one.trans_le (mass_one hp hk))
    (Real.exp_pos (-(depthRate P k*r)))
  obtain ⟨T,hT,h₁,h₂⟩ := ((eventually_ge_atTop (3*r)).and
    ((hl.eventually_le_const (half_pos hε)).and (hm'.eventually_le_const hj))).exists
  rw [← he] at h₁ h₂
  obtain ⟨u,y,ho,_⟩ := hp.optimal_exists (by linarith only [hT,hr] : 0 ≤ T) x
  have l := steady_layer hp hm hw hk hc hψ ho hx hr hT h₂
  obtain ⟨c,hc'⟩ := l.right hp hk
  have hd := layer_cost hp hk h₂ (le_refl r)
    (prefix_depth hp hm hw hk hc hψ ho hx ⟨l.pos.le,l.cover.2.2⟩)
  exact ⟨c,hc'.1,prefix_link hp hk hx ho.1 hr hT hd hc' hr',
    (l.steadyExit hp hk hc hx hc').trans (by linarith only [h₁,hr''])⟩

theorem below_contact (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (hcont : ContinuousOn ψ (wells P)) (hx : x ∈ wells P) (he : ψ x = W x) :
    ∃ c ∈ connectedComponentIn (wells P) x, c ∈ wells P ∧ exitPrice P k c ≤ ψ c := by
  obtain ⟨c,h₁,h₂,h₃⟩ := compact_link_min hp.wells_compact hx
    ((ends_defined hp k hk).2.1.sub hcont)
    (fun _ h => near_contact hp hm hw hk hc hψ hx he h)
  exact ⟨c,h₁,h₂,sub_nonpos.mp h₃⟩

end HeatRigidity
