module

public import RigidityProof.CompactMode
public import RigidityProof.StripEstimate

/-!
## Section 4. Uniform recovery from power observations on complete integer windows
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton Bounds Carleman

namespace Strip
variable {i : Fin g.n} {τ : ℝ} {x : H g}

theorem injective (i : Fin g.n) (τ : ℝ) (he : T i τ x = 0) : x = 0 := by
  apply Lp.ext
  filter_upwards [times_ae (plane_smooth i τ).continuous x,Lp.coeFn_zero ℝ 2 (dx g)]
    with ξ hi hz
  unfold T at he
  rw [he,hz,Pi.zero_apply] at hi
  rw [hz,Pi.zero_apply]
  exact (mul_eq_zero.mp hi.symm).resolve_left (Real.exp_ne_zero _)

theorem commute {Q : Op g} {m : Space g → ℝ} (hq : ActsAs Q m) (i : Fin g.n) (τ : ℝ)
    (x : H g) : T i τ (Q x) = Q (T i τ x) := by
  unfold T
  apply Lp.ext
  filter_upwards [times_ae (plane_smooth i τ).continuous (Q x),hq (times
    (plane_smooth i τ).continuous x),times_ae (plane_smooth i τ).continuous x,hq x]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

end Strip

theorem Hamilton.CompactMode.zero {hp : Model P} {b v r : H g} (h : CompactMode hp b v r) :
    r = 0 := by
  let Q := Hamilton.Q P b
  let M := (coeff hp b).2
  let i : Fin g.n := ⟨0,hp.geometry.1⟩
  let τ := g.R*(‖Q‖+‖M‖+1)+1
  have hr := hp.geometry.outer_pos
  have ht : 0 < τ := by unfold τ; positivity
  let T := Strip.T i τ
  have hq := potential hp (well_bound hp h.well)
  have hm : ActsAs M (multiplier P b (steadyPrice P b)) := by
    unfold M coeff
    rw [dite_eq_left h.well]
    exact (jet hp b h.well).weight
  have he := Strip.estimate hp.geometry h.state h.actV i ht
  have hi := Strip.estimate hp.geometry h.dual h.actR i ht
  rw [map_sub,Strip.commute hq] at he
  rw [map_add,Strip.commute hq,Strip.commute hm] at hi
  have hu : τ*‖T v‖ ≤ g.R*(‖Q‖*‖T v‖+‖T r‖) := he.trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add_left (Q.le_opNorm _) _)) hr.le)
  have hv : τ*‖T r‖ ≤ g.R*(‖Q‖*‖T r‖+‖M‖*‖T v‖) := hi.trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (Q.le_opNorm _) (M.le_opNorm _))) hr.le)
  unfold τ at hu hv
  apply Strip.injective i τ
  apply norm_eq_zero.mp
  change ‖T r‖ = 0
  linarith only [hu,hv,norm_nonneg (T r),norm_nonneg (T v),
    mul_nonneg (mul_nonneg hr.le (norm_nonneg M)) (norm_nonneg (T r)),
    mul_nonneg hr.le (norm_nonneg (T v))]

theorem recover_joint (hp : Model P) (S : ℝ) {K : ℝ} (hK : 0 < K) : recovers hp S K := by
  by_contra hn
  obtain ⟨W,hW⟩ := WindowPeak.flat_exists hn hK
  obtain ⟨W',b,a,X,h⟩ := hW.limit
  obtain ⟨Y,hy⟩ := h.rest
  obtain ⟨v,r,hm,hr⟩ := hy.mode h.start h.norm h.one
  exact hr hm.zero

def tailPower (P : Problem g) := 4 * sSup (counts P) + 1

theorem tailPower_one (P : Problem g) : 1 ≤ tailPower P := by unfold tailPower; omega

theorem tailPower_succ (P : Problem g) : tailPower P+1 = power P := rfl

theorem recover (hp : Model P) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g} {r : ℝ},
      x ∈ initialBall g R → Optimal P T x u y → r ∈ Icc 0 T → powerWindows P K r y →
      ∃ b ∈ wells P, ∀ t ∈ Icc 0 r, ‖y t-b‖ ≤ profile (tailPower P) A r t := by
  obtain ⟨S,_,hs⟩ := hp.optimal_system hR
  obtain ⟨C,hC,hc⟩ := recover_joint hp S hK
  have hm := Bounds.Cs_pos hp
  refine ⟨2*((1+3*Cs P)*C),by positivity,?_⟩
  intro T x u y r hx hy hr hw
  obtain ⟨p,hp'⟩ := hs hx hy
  exact joint_profile hp' (tailPower_one P) hC.le hr (hc hp' hr hw)

end HeatRigidity
