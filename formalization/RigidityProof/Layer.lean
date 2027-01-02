module

public import RigidityProof.LayerScale

/-!
## A finite interval with two controlled end layers
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {d r T h t s : ℝ} {x : H g} {y : Path g} {u : Input g}
  {W ψ : H g → ℝ}

structure Layer (P : Problem g) (k : ℕ) (d r T : ℝ) (x : H g)
    (u : Input g) (y : Path g) : Prop where
  opt : Optimal P T x u y
  delay : 0 ≤ d
  width : 2 ≤ r
  span : d + 3*r ≤ T
  cap : Capped P u y d T
  energy : ∀ h ∈ Icc 0 r, dissipation P y u (d+h) (T-h) ≤
    3*mass P k*Real.exp (-(depthRate P k*h))

theorem Layer.pos (l : Layer P k d r T x u y) : 0 < r := by linarith only [l.width]

theorem Layer.cover (l : Layer P k d r T x u y) :
    d+r ≤ T-r ∧ d ≤ T ∧ r ≤ T := by
  constructor <;> [skip; constructor] <;> linarith only [l.width,l.delay,l.span]

theorem Layer.part (l : Layer P k d r T x u y) (hp : Model P)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : Segment P u y s t :=
  l.opt.1.part hp.geometry hs hst ht

theorem Layer.jumps (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hh : h ∈ Icc 0 r) (hs : d+h ≤ s) (ht : t ≤ T-h) :
    4*Cs P*Real.sqrt (dissipation P y u s t) ≤ jump P k * Real.exp (-speed P k*h) :=
  jump_decay hp hk ((dissipation_mono hp l.opt.1 (add_nonneg l.delay hh.1)
    hs ht (sub_le_self _ hh.1)).trans (l.energy _ hh))

theorem layer_cost (hp : Model P) (hk : 8 ≤ k) {D G : ℝ}
    (hG : G ≤ mass P k * Real.exp (-(depthRate P k*r))) (hh : h ≤ r)
    (hd : D ≤ G + 2*mass P k*Real.exp (-(depthRate P k*h))) :
    D ≤ 3*mass P k*Real.exp (-(depthRate P k*h)) := by
  have hs := depthRate_pos hp hk
  have hi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hh hs.le))) (zero_le_one.trans (mass_one hp hk))
  linarith only [hG,hi,hd]

theorem middle_layer (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k W) (ho : Optimal P T x u y) {R : ℝ}
    (hx : x ∈ initialBall g R) (hr : 2 ≤ r) (ht : delay g R + 3*r ≤ T)
    (hG : (k:ℝ)*(excessValue P x T-W x) ≤ mass P k * Real.exp (-(depthRate P k*r))) :
    Layer P k (delay g R) r T x u y :=
  ⟨ho,delay_nonneg ..,hr,ht,capped_after_delay hp ho hx (by linarith only [hr,ht]),
    fun _ hh => layer_cost hp hk hG hh.2 (middle_depth hp hm hw hk hc ho hx
      ⟨hh.1,by linarith only [hr,ht,hh.2]⟩)⟩

theorem steady_layer (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hc : comparison P k ψ) (hψ : ∀ c ∈ wells P, ψ c ≤ W c)
    (ho : Optimal P T x u y) (hx : x ∈ wells P) (hr : 2 ≤ r) (ht : 3*r ≤ T)
    (hG : (k:ℝ)*(excessValue P x T-ψ x) ≤ mass P k * Real.exp (-(depthRate P k*r))) :
    Layer P k 0 r T x u y :=
  ⟨ho,le_rfl,hr,by linarith only [ht],capped_from_well hp ho hx,
    fun _ hh => layer_cost hp hk hG hh.2 ((dissipation_mono hp ho.1 le_rfl
      (add_nonneg le_rfl hh.1) le_rfl (sub_le_self _ hh.1)).trans
        (prefix_depth hp hm hw hk hc hψ ho hx ⟨hh.1,by linarith only [hr,ht,hh.2]⟩))⟩

end HeatRigidity
