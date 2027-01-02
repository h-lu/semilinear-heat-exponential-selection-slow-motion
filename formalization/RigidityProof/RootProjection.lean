module

public import RigidityProof.ChainClosure
public import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
## A continuous retraction onto the counted subspace
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral

namespace Axis

variable {U : Mat g} {x y z w : CPair g} {s t : ℂ} {ν μ : ℝ} {b : H g} {hp : Model P}

def multiplicity (P : Problem g) : ℕ := sSup (counts P)

theorem multiplicity_pos (hp : Model P) : 0 < multiplicity P :=
  (counts_greatest hp).2 (show 1 ∈ counts P from Or.inl rfl)

theorem roots_dim (hp : Model P) (hb : b ∈ wells P) :
    FiniteDimensional ℂ (roots (Hamilton.V hp b)) ∧
    Module.finrank ℂ (roots (Hamilton.V hp b)) ≤ multiplicity P := by
  let U := Hamilton.V hp b
  let A := {x | ∃ ν : ℝ, Chain U (point ν) x}
  let D := {d : ℕ | ∃ v : Fin d → CPair g, LinearIndependent ℂ v ∧ ∀ i, v i ∈ A}
  have hn : D.Nonempty := ⟨0,fun _ => 0,linearIndependent_empty_type,Fin.elim0⟩
  have hd : ∀ d ∈ D, d ≤ multiplicity P := by
    rintro d ⟨v,hv,he⟩
    refine (counts_greatest hp).2 (Or.inr ⟨_,_,_,steadyTriple hp hb,v,hv,fun i => ?_⟩)
    obtain ⟨ν,hν⟩ := he i
    exact Chain.actual hb hν
  have he := Nat.sSup_mem hn (show BddAbove D from ⟨_,fun d h => hd d h⟩)
  obtain ⟨v,hv,hm⟩ := he
  have hsub : A ⊆ Submodule.span ℂ (range v) := by
    intro x hx
    by_contra h
    have hh : sSup D+1 ∈ D := by
      refine ⟨_,hv.finCons h,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hm i
    exact (Nat.lt_succ_self _).not_ge (le_csSup ⟨_,fun d h => hd d h⟩ hh)
  have heq : roots (Hamilton.V hp b) = Submodule.span ℂ (range v) :=
    le_antisymm (Submodule.span_le.mpr hsub)
      (Submodule.span_mono (range_subset_iff.mpr hm))
  rw [heq,finrank_span_eq_card hv,Fintype.card_fin]
  exact ⟨FiniteDimensional.span_of_finite _ (finite_range _),hd _ ⟨v,hv,hm⟩⟩

theorem root_projection (hp : Model P) (hb : b ∈ wells P) :
    ∃ F : CMat g, (∀ x ∈ roots (Hamilton.V hp b), F x = x) ∧
      ∀ v : Fin (multiplicity P+1) → CPair g, ∃ a : Fin (multiplicity P+1) → ℂ,
        (∃ i, a i ≠ 0) ∧ F (∑ i, a i • v i) = 0 := by
  obtain ⟨hfin,hN⟩ := roots_dim hp hb
  let W := roots (Hamilton.V hp b)
  obtain ⟨f,hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional W
  refine ⟨W.subtypeL.comp f,fun x hx => congrArg Subtype.val (hf ⟨x,hx⟩),fun v => ?_⟩
  have hi : ¬LinearIndependent ℂ (f ∘ v) := by
    intro h
    have hu := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hu
    exact (Nat.lt_succ_self _).not_ge (hu.trans hN)
  rw [Fintype.linearIndependent_iff] at hi
  push Not at hi
  obtain ⟨a,ha,i,hi⟩ := hi
  refine ⟨a,⟨i,hi⟩,?_⟩
  simp only [Function.comp_apply] at ha
  rw [ContinuousLinearMap.comp_apply,map_sum]
  simp only [map_smul,ha,map_zero]

end Axis

end HeatRigidity
