module

public import RigidityProof.RootPacking
public import RigidityProof.HighShift
public import RigidityProof.UniformFrame

/-!
## Lemma 6.1, unconditional finiteness of the total algebraic count

A single shift i(K+1) converts every relation of a Jordan chain to a relation
for the resolvent modulo the span already found. Compactness is uniform in
the steady label. No assumption on the stationary geometry or on observation.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch.Spectral RootPacking

namespace Axis

variable {K ν : ℝ} {U : Mat g} {R : CMat g} {V : Submodule ℂ (CPair g)}

theorem shift_change {s t : ℂ} {x y : CPair g} (h : Shifted U s x y) :
    Shifted U t x (y+(s-t) • x) := by
  rw [Shifted,add_assoc,← add_smul,sub_add_cancel]
  exact h

theorem predecessor (hK : 0 ≤ K) (hν : |ν| ≤ K)
    (hR : ∀ x y, Shifted U (point (K+1)) x y ↔ x = R y)
    (hi : Invariant R V) (hf : Full (2*K+1)⁻¹ R V)
    {x y : CPair g} (h : Shifted U (point ν) x y) (hy : y ∈ V) : x ∈ V := by
  let d := point ν - point (K+1)
  have hn : d ≠ 0 := by
    intro hz
    have heq := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_point,norm_point,abs_of_pos (by positivity : 0 < K+1)] at heq
    linarith only [hν,heq]
  have hb : ‖d‖ ≤ 2*K+1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_point,norm_point,abs_of_pos (by positivity : 0 < K+1)]
    linarith only [hν]
  apply hf x d⁻¹ (by rw [norm_inv]; exact (inv_le_inv₀ (by positivity) (norm_pos_iff.mpr hn)).mpr hb)
  have hx : x = R (y+d • x) := (hR _ _).mp (shift_change h)
  have hm := congrArg (fun z => d⁻¹ • z) hx
  rw [map_add,map_smul,smul_add,inv_smul_smul₀ hn] at hm
  rw [hm,sub_add_eq_sub_sub,sub_right_comm,sub_self,zero_sub]
  exact V.neg_mem (V.smul_mem _ (hi _ hy))

theorem chain_mem (hK : 0 ≤ K) (hU : ∀ X, ‖cx U X‖ ≤ K * ‖X‖)
    (hR : ∀ x y, Shifted U (point (K+1)) x y ↔ x = R y)
    (hi : Invariant R V) (hf : Full (2*K+1)⁻¹ R V)
    {n : ℕ} (z : ℕ → CPair g) (hz : z n = 0)
    (hs : ∀ i < n, Shifted U (point ν) (z i) (z (i+1))) : z 0 ∈ V := by
  by_cases hv : |ν| ≤ K
  · exact Nat.decreasingInduction' (motive := fun i => z i ∈ V)
      (fun i hi' _ => predecessor hK hv hR hi hf (hs i hi'))
      (Nat.zero_le n) (by rw [hz]; exact V.zero_mem)
  have he : z 0 = 0 := by
    refine Nat.decreasingInduction' (motive := fun i => z i = 0) ?_ (Nat.zero_le n) hz
    intro i h _ he
    have hb := bound hU (hs i h)
    rw [he,norm_zero] at hb
    by_contra hn
    exact (mul_pos (sub_pos.mpr (not_le.mp hv)) (norm_pos_iff.mpr hn)).not_ge hb
  rw [he]
  exact V.zero_mem

end Axis

theorem uniform_count (hp : Model P) :
    ∃ n : ℕ, ∀ b a p, Triple P b a p → ∃ V : Submodule ℂ (CPair g),
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ n ∧ ∀ x, imaginaryRoot P b p x → x ∈ V := by
  obtain ⟨K,hK,h⟩ := uniform_frame hp
  obtain ⟨S,hS,hm⟩ := Axis.compact_range hp.geometry hK
  obtain ⟨n,hn⟩ := RootPacking.uniform S hS (show 0 < (2*K+1)⁻¹ by positivity)
  refine ⟨n,fun b a p ht => ?_⟩
  obtain ⟨J⟩ := ht.linearized hp
  have hU := h b a p ht J
  obtain ⟨R,hR⟩ := Axis.inverse hp.geometry hK hU
  obtain ⟨V,hf,hv,hi,hfull⟩ := hn R (fun y hy => hm _ hU _ _ ((hR _ _).mpr rfl) hy)
  refine ⟨V,hf,hv,?_⟩
  rintro x ⟨ν,d,z,_,hx,hz,hs⟩
  rw [← hx]
  exact Axis.chain_mem (ν := ν) hK hU hR hi hfull z hz
    (fun i hi => (shift_iff hp.geometry J).mp (hs i hi))

theorem counts_greatest (hp : Model P) : IsGreatest (counts P) (sSup (counts P)) := by
  obtain ⟨n,h⟩ := uniform_count hp
  have hn : (counts P).Nonempty := ⟨1,Or.inl rfl⟩
  have hb : BddAbove (counts P) := by
    refine ⟨max 1 n,?_⟩
    rintro d (rfl|⟨b,a,p,ht,v,hv,he⟩)
    · exact le_max_left _ _
    obtain ⟨V,hfin,hV,hc⟩ := h _ _ _ ht
    have hd := (hv.codRestrict V (fun i => hc _ (he i))).fintype_card_le_finrank
    rw [Fintype.card_fin] at hd
    exact (hd.trans hV).trans (le_max_right _ _)
  exact ⟨Nat.sSup_mem hn hb,fun _ hx => le_csSup hb hx⟩

end HeatRigidity
