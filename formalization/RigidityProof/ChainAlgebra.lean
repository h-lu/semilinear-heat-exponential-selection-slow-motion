module

public import RigidityProof.Count
public import RigidityProof.PhaseLabel

/-!
## Linear closure of the exact complex Dirichlet chains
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

theorem shifted_zero (hg : Allowed g) (U : Mat g) (s : ℂ) : Shifted U s 0 0 := by
  simp [shifted_iff hg]

theorem shifted_unique (h : Shifted U s x y) (h' : Shifted U s x z) : y = z :=
  add_right_cancel (show y+s • x = z+s • x from Switch.Spectral.ext (h.1.unique h'.1) (h.2.unique h'.2))

theorem shifted_add (hg : Allowed g) (h : Shifted U s x y) (h' : Shifted U s z w) :
    Shifted U s (x+z) (y+w) := by
  rw [shifted_iff hg] at *
  rw [map_add,add_sub_add_comm,map_add,← h,← h']

theorem shifted_smul (hg : Allowed g) (h : Shifted U s x y) (a : ℂ) :
    Shifted U s (a • x) (a • y) := by
  rw [shifted_iff hg] at *
  rw [map_smul,← smul_sub,map_smul,← h]

theorem shifted_sub (hg : Allowed g) (h : Shifted U s x y) (h' : Shifted U s z w) :
    Shifted U s (x-z) (y-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using shifted_add hg h (shifted_smul hg h' (-1))

theorem shifted_sum {ι : Type} (hg : Allowed g) (I : Finset ι) {a : ι → ℂ}
    {X Y : ι → CPair g} (h : ∀ i ∈ I, Shifted U s (X i) (Y i)) :
    Shifted U s (∑ i ∈ I, a i • X i) (∑ i ∈ I, a i • Y i) := by
  rw [shifted_iff hg,map_sum,← Finset.sum_sub_distrib,map_sum]
  exact Finset.sum_congr rfl fun i hi => (shifted_iff hg).mp (shifted_smul hg (h _ hi) _)

inductive Chain (U : Mat g) (s : ℂ) : CPair g → Prop where
  | zero : Chain U s 0
  | next {x y : CPair g} : Shifted U s x y → Chain U s y → Chain U s x

theorem Chain.smul (hg : Allowed g) (h : Chain U s x) (a : ℂ) : Chain U s (a • x) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | next h _ ih => exact .next (shifted_smul hg h a) ih

theorem Chain.add (hg : Allowed g) (h : Chain U s x) (h' : Chain U s y) : Chain U s (x+y) := by
  induction h generalizing y with
  | zero => rwa [zero_add]
  | next h hx ih =>
    cases h' with
    | zero => rw [add_zero]; exact .next h hx
    | next he hh => exact .next (shifted_add hg h he) (ih hh)

def roots (U : Mat g) : Submodule ℂ (CPair g) :=
  Submodule.span ℂ {x | ∃ ν : ℝ, Chain U (point ν) x}

theorem Chain.mem (h : Chain U (point ν) x) : x ∈ roots U :=
  Submodule.subset_span ⟨ν,h⟩

theorem Chain.actual (hb : b ∈ wells P) (h : Chain (Hamilton.V hp b) (point ν) x) :
    imaginaryRoot P b (steadyPrice P b) x := by
  rw [Hamilton.V_eq hp hb] at h
  let J := Hamilton.jet hp b hb
  suffices ∃ (n : ℕ) (z : ℕ → CPair g), 0 < n ∧ z 0 = x ∧ z n = 0 ∧
      ∀ i < n, Shifted (frame hp.geometry J) (point ν) (z i) (z (i+1)) by
    obtain ⟨n,z,hn,hx,hz,he⟩ := this
    exact ⟨ν,n,z,hn,hx,hz,fun i hi => (shift_iff hp.geometry J).mpr (he i hi)⟩
  induction h with
  | zero => exact ⟨1,fun _ => 0,by decide,rfl,rfl,fun _ _ => shifted_zero hp.geometry _ _⟩
  | @next x y h _ ih =>
    obtain ⟨n,z,hn,hy,hz,he⟩ := ih
    refine ⟨n+1,fun i => Nat.casesOn i x z,Nat.succ_pos _,rfl,hz,?_⟩
    rintro (_|i) hi
    · change Shifted _ _ x (z 0); rw [hy]; exact h
    exact he i (Nat.lt_of_succ_lt_succ hi)

end Axis

end HeatRigidity
