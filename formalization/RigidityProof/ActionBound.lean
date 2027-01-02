module

public import RigidityProof.Erase

/-!
## Closing the short action bound by optimality, uniformly in the horizon
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Bounds
variable {s t T q A : ℝ} {x : H g} {y : Path g} {u : Input g}

def ratio (P : Problem g) := 64 * (1 + P.β * τ g ^ 2)

theorem ratio_large (hp : Model P) : 64 ≤ ratio P := by
  unfold ratio
  linarith only [mul_nonneg hp.beta_pos.le (sq_nonneg (τ g))]

theorem ratio_two (hp : Model P) : 2 ≤ ratio P := (by norm_num : (2:ℝ) ≤ 64).trans (ratio_large hp)

theorem ratio_pos (hp : Model P) : 0 < ratio P := two_pos.trans_le (ratio_two hp)

def overlap (P : Problem g) := (ratio P)^2 * (P.β * τ g ^ 2) * (Z₀ P)^2

def allowance (P : Problem g) (x : H g) :=
  (ratio P)^2 * (1 + ‖x‖^2 + (Z₀ P)^2)

theorem overlap_nonneg (hp : Model P) : 0 ≤ overlap P := by
  have h := hp.beta_pos
  unfold overlap; positivity

theorem allowance_nonneg (P : Problem g) (x : H g) : 0 ≤ allowance P x := by
  unfold allowance; positivity

def margin (P : Problem g) (T : ℝ) (x : H g) (u : Input g) (y : Path g) :=
  allowance P x + maxAction P u y T (width g (ratio P))

theorem margin_pos (hp : Model P) (hy : Heat P T x u y) :
    0 < margin P T x u y := by
  have hq := ratio_pos hp
  apply add_pos_of_pos_of_nonneg _ (maxAction_nonneg hp hy (width_pos hp.geometry hq).le)
  unfold allowance; positivity

theorem margin_state (hp : Model P) (hy : Heat P T x u y) :
    StateBound y T (Real.sqrt (margin P T x u y)) := by
  have hq : 1 ≤ ratio P := one_le_two.trans (ratio_two hp)
  have hi : ‖x‖^2 ≤ allowance P x :=
    (show ‖x‖^2 ≤ 1+‖x‖^2+(Z₀ P)^2 by linarith only [sq_nonneg (Z₀ P)]).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq))
  intro t ht
  exact Real.le_sqrt_of_sq_le ((window_state hp hy (ratio_two hp) ht).trans
    (add_le_add_left hi _))

theorem action_enlarged (hp : Model P) (ho : Optimal P T x u y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    4*τ g*action P u y s t ≤ 2*P.β*τ g*(t-s)*(Z₀ P)^2 + 8*overlap P +
      3/4*margin P T x u y := by
  let A := margin P T x u y
  let S := Real.sqrt A
  let D := S / ratio P
  have hq := ratio_pos hp
  have hτ := τ_pos hp.geometry
  have hβ := hp.beta_pos
  have ha : 0 < A := margin_pos hp ho.1
  have hs2 : S^2 = A := Real.sq_sqrt ha.le
  have he : ratio P * D = S := mul_div_cancel₀ _ hq.ne'
  have hd : 0 ≤ D := div_nonneg (Real.sqrt_nonneg _) hq.le
  have hD : D ≤ S := div_le_self (Real.sqrt_nonneg _) (one_le_two.trans (ratio_two hp))
  have hinit : ‖x‖^2 + (Z₀ P)^2 ≤ D^2 := by
    rw [show D^2 = A / ratio P^2 by rw [← hs2]; exact div_pow _ _ _]
    apply (le_div_iff₀' (by positivity : 0 < ratio P ^ 2)).mpr
    unfold A margin allowance
    linarith only [sq_nonneg (ratio P),maxAction_nonneg hp ho.1 (width_pos hp.geometry hq).le]
  have hx := le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hinit) hd
  have hz := le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hinit) hd
  have hS : StateBound y T S := margin_state hp ho.1
  have hm : maxAction P u y T (width g (ratio P)) ≤ S^2 := by
    rw [hs2]
    exact le_add_of_nonneg_left (allowance_nonneg P x)
  obtain ⟨a,b,ha',has,htb,hb,hl,hya,hyb⟩ :=
    energy_cuts hp ho.1 hq hs hst ht hd hx (he.symm ▸ hS) (he.symm ▸ hm)
  have hi := (action_mono hp ho.1 ha' has htb hb).trans
    (deletion hp ho hS (hz.trans hD) ha' (has.trans (hst.trans htb)) hb hD hya hyb)
  have hi' := hi.trans (add_le_add_left (mul_le_mul_of_nonneg_right hl
    (hp.running_nonneg 0 0)) _)
  rw [rest_cost hp,width] at hi'
  have hsmall : 4*τ g*(10*P.β*τ g*S*D) ≤ 3/4*A := by
    have he' : 40*P.β*τ g^2 ≤ 3/4 * ratio P := by
      unfold ratio
      linarith only [mul_nonneg hp.beta_pos.le (sq_nonneg (τ g))]
    calc
      _ = 40*P.β*τ g^2 * (S*D) := by ring
      _ ≤ 3/4 * ratio P * (S*D) := mul_le_mul_of_nonneg_right he'
        (mul_nonneg (Real.sqrt_nonneg _) hd)
      _ = 3/4*A := by rw [show S*D = D*S by ring,← mul_assoc, mul_assoc _ (ratio P),he,
        mul_assoc,← sq,hs2]
  change _ ≤ _ + 3/4*A
  unfold overlap
  linarith only [hsmall,mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 4*τ g)]

theorem margin_bound (hp : Model P) (ho : Optimal P T x u y) :
    margin P T x u y ≤ 4 * allowance P x + 48 * overlap P := by
  have hq := ratio_pos hp
  have hβ := hp.beta_pos
  have hτ := τ_pos hp.geometry
  have hM : maxAction P u y T (width g (ratio P)) ≤ 12 * overlap P +
      3/4*margin P T x u y := by
    refine csSup_le ⟨0,segment_exists ho.1 (width_pos hp.geometry hq).le⟩ ?_
    rintro _ ⟨a,b,ha,hab,hb,hl,rfl⟩
    apply (action_enlarged hp ho ha hab hb).trans
    apply add_le_add_left
    unfold overlap
    unfold width at hl
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ P.β*τ g*Z₀ P^2)]
  unfold margin at *
  linarith only [hM]

end Bounds

end HeatRigidity
