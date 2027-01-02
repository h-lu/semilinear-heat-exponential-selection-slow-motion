module

public import RigidityProof.TravelPrice

/-!
## One unit of travel, including the change of label
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {φ : H g → ℝ} {ε T : ℝ} {x b c : H g}
  {u : Input g} {y z : Path g}

def travelFactor (g : Geometry) := (1-Real.exp (-lam g))⁻¹
def travelCost (P : Problem g) (k : ℕ) :=
  remainder P*travelFactor g^2+k+d₀ P*travelFactor g

theorem travelFactor_pos (hp : Model P) : 0 < travelFactor g :=
  inv_pos.mpr (exp_gap hp.geometry)

theorem remainder_nonneg (hp : Model P) : 0 ≤ remainder P :=
  div_nonneg (D_pos hp).le (mul_nonneg (by norm_num) (lam_pos hp.geometry).le)

theorem travelCost_nonneg (hp : Model P) (k : ℕ) : 0 ≤ travelCost P k := by
  have := remainder_nonneg hp
  have := d₀_pos hp
  have := travelFactor_pos hp
  unfold travelCost
  positivity

theorem travel_error (hp : Model P) (hb : b ∈ wells P)
    (hy : Heat P 1 x (fun _ => steadyInput P b) y)
    (hx : ‖x-b‖ ≤ travelFactor g * ε) (hd : ‖b-c‖ ≤ ε) :
    ‖y 1-c‖ ≤ travelFactor g * ε := by
  have hi := sharp_contract hp hy ((steadyInput_mem hb).1.heat hp.geometry zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [dist_eq_norm,dist_eq_norm,mul_one] at hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    ((add_le_add (hi.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)) hd).trans_eq ?_)
  change Real.exp (-lam g)*(travelFactor g*ε)+ε = _
  have he : (1-Real.exp (-lam g))*travelFactor g = 1 := mul_inv_cancel₀ (exp_gap hp.geometry).ne'
  linarith only [congrArg (· * ε) he]

theorem relabel_charge (hp : Model P) (hc : comparison P k φ)
    (hb : b ∈ wells P) (h' : c ∈ wells P)
    (hx : ‖x-c‖ ≤ travelFactor g * ε) (hd : ‖b-c‖ ≤ ε) :
    charge φ c (steadyPrice P c) x - charge φ b (steadyPrice P b) x ≤
      (k + d₀ P*travelFactor g)*ε^2 := by
  rw [norm_sub_rev] at hd
  have hi := charge_jet hp hc h' hb
  have hs := (price_slope hp h' hb).trans
    (mul_le_mul_of_nonneg_left hd (d₀_pos hp).le)
  have hh := (real_inner_le_norm (steadyPrice P c-steadyPrice P b) (x-c)).trans
    (mul_le_mul hs hx (norm_nonneg _) ((norm_nonneg _).trans hs))
  rw [inner_sub_left,inner_sub_right (steadyPrice P b)] at hh
  unfold charge at hi ⊢
  rw [inner_sub_right] at hi
  rw [inner_sub_right (steadyPrice P b)]
  linarith only [hh,hi,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) hd 2) (Nat.cast_nonneg (α := ℝ) k)]

theorem travel_step (hp : Model P) (hc : comparison P k φ)
    (hb : b ∈ wells P) (h' : c ∈ wells P)
    (hy : Heat P 1 x (fun _ => steadyInput P b) y)
    (hr : ∀ r ∈ Icc 0 1, BoundedBy (y r) (Yc P))
    (hx : ‖x-b‖ ≤ travelFactor g * ε) (hd : ‖b-c‖ ≤ ε) :
    cost P 1 (fun _ => steadyInput P b) y - m P +
      charge φ c (steadyPrice P c) (y 1) ≤ charge φ b (steadyPrice P b) x + travelCost P k*ε^2 := by
  have hi := relabel_charge hp hc hb h' (travel_error hp hb hy hx hd) hd
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (remainder_nonneg hp)
  unfold charge at hi ⊢
  unfold travelCost
  linarith only [hi,he,travel_price hp hb hy hr]

theorem travel_range (hp : Model P) (hb : b ∈ wells P)
    (hy : Heat P T b u y) (hz : Heat P 1 (y T) (fun _ => steadyInput P c) z)
    (hu : ∀ᵐ r ∂dt 0 (T+1), ‖joinAt T u (fun _ => steadyInput P c) r‖ ≤ (scales P).cap) :
    ∀ r ∈ Icc 0 1, BoundedBy (z r) (Yc P) := by
  intro r hr
  rw [← join_right hz.2.2.2.1.symm zero_le_one hr]
  exact capped_replay hp (hy.join hz hp) (well_in_cap hp hb) hu _
    ⟨add_nonneg hy.1 hr.1,add_le_add le_rfl hr.2⟩

end HeatRigidity
