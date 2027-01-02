module

public import RigidityProof.RayContraction

/-!
## Small relative Taylor errors for the signed field, including rough spatial data
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Axis

namespace Hamilton

variable {W : H g → ℝ} {A B S R L a d K s t : ℝ} {x y b c : H g} {hp : Model P}
  {X Y Z : ℝ → E g}

variable {μ : ℝ}

theorem field_relative (hp : Model P) (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : E g} {b : H g}, b ∈ wells P → X ∈ box g S →
      BoundedBy (X.1-b) δ →
      let f := field hp X-field hp (label P b)-V hp b (X-label P b)
      pairSq f.1 f.2 ≤ μ^2 * pairSq (X.1-b) (X.2-(-steadyPrice P b)) := by
  let R := size P S
  have hr : S ≤ R := le_max_left ..
  obtain ⟨δ,hδ,he⟩ := hp.relative R (hS.trans hr) hμ
  refine ⟨δ,hδ,?_⟩
  intro X b hb hx hd f
  let J := jet hp b hb
  let c := -steadyPrice P b
  have hi := mem_size hp hb S
  have h₁ : f.1 = J.Q (X.1-b) - (react P X.1-react P b) := by
    simp only [f,V_eq hp hb,Prod.fst_sub,frame,blocks_apply,field,label,map_sub,J]
    abel
  have h₂ : f.2 = (field hp X).2-(field hp (label P b)).2-
      (J.M (X.1-b)+J.Q (X.2-c)) := by
    unfold f
    rw [V_eq hp hb]
    rfl
  have hu : pairSq f.1 (-f.2) = pairSq f.1 f.2 := by simp [pairSq]
  rw [← hu,h₁,h₂]
  refine he hi.1 (hx.1.mono hr) hi.2 hd ?_ ?_
  · filter_upwards [reaction hp hx.1,reaction hp hi.1,J.potential (X.1-b),
      Lp.coeFn_sub (J.Q (X.1-b)) (react P X.1-react P b),
      Lp.coeFn_sub (react P X.1) (react P b),Lp.coeFn_sub X.1 b] with ξ h₁ h₂ h₃ h₄ h₅ h₆
    simp only [label] at h₂
    simp only [h₄,h₅,h₆,Pi.sub_apply,h₃,h₁,h₂,rem₁]
    ring
  filter_upwards [field_ae hp hx.1,field_ae hp hi.1,J.weight (X.1-b),J.potential (X.2-c),
    Lp.coeFn_sub X.1 b,Lp.coeFn_sub X.2 c,Lp.coeFn_neg (steadyPrice P b),
    Lp.coeFn_add (J.M (X.1-b)) (J.Q (X.2-c)),Lp.coeFn_sub (field hp X).2 (field hp (label P b)).2,
    Lp.coeFn_sub ((field hp X).2-(field hp (label P b)).2) (J.M (X.1-b)+J.Q (X.2-c)),
    Lp.coeFn_neg ((field hp X).2-(field hp (label P b)).2-(J.M (X.1-b)+J.Q (X.2-c)))]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hi hj
  change (field hp (label P b)).2 ξ = deriv P.f (b ξ)*c ξ + source P b ξ at h₂
  have hc : c ξ = -steadyPrice P b ξ := h₇
  simp only [hj,hi,h₉,h₈,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,h₁,h₂,h₃,h₄,h₅,h₆,
    multiplier,rem₂,rem₁,h₇,hc]
  linarith only [source_diff P X.1 b ξ]

end Hamilton

end HeatRigidity
