module

public import RigidityProof.Joint

/-!
## The signed Hamiltonian field on bounded states

Coordinates are (y,−p), including on actual finite optimizers. The field
is evaluated only where the pointwise formulas define spatial L² functions.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Hamilton

variable {R S : ℝ} {hp : Model P} {x b q : H g} {X Y : E g}

def box (g : Geometry) (R : ℝ) := {X : E g | BoundedBy X.1 R ∧ BoundedBy X.2 R}

theorem bounded_neg (h : BoundedBy x R) : BoundedBy (-x) R := by
  filter_upwards [h,Lp.coeFn_neg x] with ξ h he
  rwa [he,Pi.neg_apply,abs_neg]

def react (P : Problem g) (x : H g) := Classical.epsilon (Reaction P x)

theorem reaction (hp : Model P) (h : BoundedBy x R) : Reaction P x (react P x) := by
  apply Classical.epsilon_spec
  obtain ⟨n,hn⟩ := exists_nat_ge R
  refine ⟨clippedReaction hp n x,?_⟩
  filter_upwards [h,clipped_ae hp n x] with ξ h he
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.trans hn)
  rw [he,clip,max_eq_left h₁,min_eq_left h₂]

def Q (P : Problem g) (x : H g) : Op g :=
  Classical.epsilon fun L => ActsAs L (fun ξ => deriv P.f (x ξ))

theorem potential (hp : Model P) (h : BoundedBy x R) :
    ActsAs (Q P x) (fun ξ => deriv P.f (x ξ)) := by
  obtain ⟨J⟩ := h.linearized hp h
  exact Classical.epsilon_spec (p := fun L => ActsAs L (fun ξ => deriv P.f (x ξ))) ⟨_,J.potential⟩

def field (hp : Model P) (X : E g) : E g :=
  (inside hp.geometry X.2 - react P X.1,Q P X.1 X.2 + sourceField hp X.1)

theorem field_ae (hp : Model P) (h : BoundedBy X.1 R) :
    ∀ᵐ ξ ∂dx g, (field hp X).2 ξ = deriv P.f (X.1 ξ) * X.2 ξ + source P X.1 ξ := by
  filter_upwards [potential hp h X.2,sourceField_ae hp X.1,
    Lp.coeFn_add (Q P X.1 X.2) (sourceField hp X.1)] with ξ hq hs he
  simp only [field,he,Pi.add_apply,hq,hs]

theorem dual_eq (hp : Model P) (h : BoundedBy X.1 R) :
    ∀ᵐ ξ ∂dx g, -(-(field hp X).2) ξ - (0 : H g) ξ +
        deriv P.f (X.1 ξ) * (-X.2) ξ = source P X.1 ξ := by
  filter_upwards [field_ae hp h,Lp.coeFn_neg X.2,Lp.coeFn_neg (field hp X).2,
    Lp.coeFn_zero ℝ 2 (dx g)] with ξ he hq hh hz
  simp only [hq,hh,he,hz,Pi.neg_apply,Pi.zero_apply]
  ring

theorem field_lip (hp : Model P) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ∈ box g R, ∀ Y ∈ box g R,
      ‖field hp X-field hp Y‖ ≤ K*‖X-Y‖ := by
  obtain ⟨A,ha⟩ := hp.reaction_lipschitz R
  obtain ⟨B,C,hb⟩ := hp.adjoint_lipschitz R R
  let K := 1+|A|+Real.sqrt (2*(B^2+C^2))
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,fun X hx Y hy => ?_⟩
  have hu : ‖X.1-Y.1‖ ≤ ‖X-Y‖ := le_max_left _ _
  have hv : ‖X.2-Y.2‖ ≤ ‖X-Y‖ := le_max_right _ _
  apply max_le
  · change ‖inside hp.geometry X.2-react P X.1-(inside hp.geometry Y.2-react P Y.1)‖ ≤ _
    rw [sub_sub_sub_comm,← map_sub]
    have hf := (ha hx.1 hy.1 (reaction hp hx.1) (reaction hp hy.1)).trans
      (mul_le_mul (le_abs_self _) hu (norm_nonneg _) (abs_nonneg _))
    refine (norm_sub_le _ _).trans ((add_le_add ((inside_le _ _).trans hv) hf).trans ?_)
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (norm_nonneg _)
  change ‖(field hp X).2-(field hp Y).2‖ ≤ _
  have he := hb hx.1 hy.1 (bounded_neg hy.2) (dual_eq hp hx.1) (dual_eq hp hy.1)
  rw [neg_sub_neg,neg_sub,sub_self,sub_zero,neg_sub_neg,norm_sub_rev Y.2] at he
  apply le_of_sq_le_sq _ (by positivity)
  have hr : Real.sqrt (2*(B^2+C^2)) ≤ K := le_add_of_nonneg_left (by positivity)
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2)
    (sq_nonneg ‖X-Y‖)
  rw [Real.sq_sqrt (by positivity)] at hi
  rw [mul_pow]
  linarith only [he,hi,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg B),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg C)]

theorem field_cont (hp : Model P) (R : ℝ) : ContinuousOn (field hp) (box g R) := by
  obtain ⟨K,hK,he⟩ := field_lip hp R
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨K,hK.le⟩) (fun X hx Y hy => by
    rw [dist_eq_norm,dist_eq_norm]; exact he _ hx _ hy)).continuousOn

def label (P : Problem g) (b : H g) : E g := (b,-steadyPrice P b)

def size (P : Problem g) (S : ℝ) := max S (max (stateRadius P) (sSup (adjointSizes P)))

theorem mem_size (hp : Model P) (hb : b ∈ wells P) (S : ℝ) :
    label P b ∈ box g (size P S) :=
  ⟨(well_bound hp hb).mono ((le_max_left _ _).trans (le_max_right _ _)),
    (bounded_neg (triple_adjoint_bound hp (steadyTriple hp hb))).mono
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end Hamilton

end HeatRigidity
