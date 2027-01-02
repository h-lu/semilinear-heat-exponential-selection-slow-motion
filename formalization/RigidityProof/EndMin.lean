module

public import RigidityProof.FiniteRegular

/-!
## Passing the constrained minimum to the infinite horizon

All representatives from the original definition are covered. To identify their
costs with those on the Hilbert space of increments, compare both to exactly
the same finite-interval replay.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {D : Set ℝ} {k : ℕ} {A : ℝ} {X : Type} [MetricSpace X]

theorem end_minimum (hp : Model P) (hk : 8 ≤ k) (hA : 0 ≤ A)
    {init b : X → H g} (hi : Continuous init) (hb : Continuous b) (hw : ∀ x, b x ∈ wells P)
    {E : X → Input g → Path g → Prop}
    (hs : ∀ x u, Fits D (steadyInput P (b x)) (amplitude k A) (speed P k) u →
      ∃ y, E x u y ∧ (∀ z, E x u z → EqOn z y D) ∧ IntegrableOn (density P u y) D)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ s T : ℝ, 0 ≤ T ∧ Icc s (s+T) ⊆ D ∧
      ∀ x u y, Fits D (steadyInput P (b x)) (amplitude k A) (speed P k) u → E x u y →
       |(∫ t in D, density P u y t) - finiteExcess P T (init x) (offset s u)| ≤ ε) :
    (∀ x, endDefined P k A D (b x) (E x)) ∧
    Continuous (fun x => sInf (endCosts P k A D (b x) (E x))) := by
  let K := increments g D (amplitude k A) (speed P k)
  let a := fun x => steadyInput P (b x)
  have hc : Continuous a := (steadyInput_cont hp).comp_continuous hb hw
  have hK : WeakCompact K := increments_compact g D (amp_nonneg hA k) (speed_pos hp hk)
  choose! Y hY using fun x v => fun hv : v ∈ K => hs x _ (withBase_fits hv (a x))
  let F (x : X) (v : Incr g D) := ∫ t in D, density P (withBase (a x) v) (Y x v) t
  have happrox (ε : ℝ) (hε : 0 < ε) :
      ∃ G : X → Incr g D → ℝ, RegularCost K G ∧
        ∀ x v, v ∈ K → ∀ u y, withBase (a x) v =ᵐ[volume.restrict D] u →
          Fits D (a x) (amplitude k A) (speed P k) u → E x u y →
          |(∫ t in D, density P u y t) - G x v| ≤ ε := by
    obtain ⟨s,T,hT,hsub,he⟩ := ha ε hε
    refine ⟨_,finite_regular hp hT hsub hi hc K,fun x v _ u y hv hu hy => ?_⟩
    have heq := (localInput_ae hsub (a x) v).trans (pull_ae hsub hv)
    rw [finiteExcess_congr hp hT (init x) (Lp.memLp _) heq]
    exact he x u y hu hy
  have hf : RegularCost K F := by
    apply regularCost_uniform
    intro ε hε
    obtain ⟨G,hG,he⟩ := happrox ε hε
    exact ⟨G,hG,fun x v hv => he x v hv _ _ EventuallyEq.rfl
      (withBase_fits hv _) (hY x v hv).1⟩
  have heq (x : X) : endCosts P k A D (b x) (E x) = F x '' K := by
    ext r
    constructor
    · rintro ⟨u,y,hu,hy,_,rfl⟩
      have hfit := (enveloped_iff hp hk (hw x)).mp hu
      obtain ⟨v,hv,he⟩ := hfit.obtain_increment (speed_pos hp hk)
      refine ⟨v,hv,?_⟩
      by_contra hn
      have hn' := abs_pos.mpr (sub_ne_zero.mpr hn)
      obtain ⟨G,_,he'⟩ := happrox _ (div_pos hn' (by norm_num : (0:ℝ) < 3))
      have h₁ : |F x v - G x v| ≤ _ := he' x v hv _ _ EventuallyEq.rfl
        (withBase_fits hv _) (hY x v hv).1
      have h₂ := he' x v hv _ _ he hfit hy
      rw [abs_sub_comm] at h₂
      linarith only [hn',h₁,h₂,abs_sub_le (F x v) (G x v) (∫ t in D, density P u y t)]
    rintro ⟨v,hv,rfl⟩
    exact ⟨_,_,(enveloped_iff hp hk (hw x)).mpr (withBase_fits hv _),
      (hY x v hv).1,(hY x v hv).2.2,rfl⟩
  constructor
  · intro x
    refine ⟨fun u hu => hs x u ((enveloped_iff hp hk (hw x)).mp hu),?_⟩
    rw [heq x]
    exact hf.minimum hK x
  simp_rw [heq]
  exact hf.continuous hK

end HeatRigidity
