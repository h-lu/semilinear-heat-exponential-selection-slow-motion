module

public import RigidityProof.CrossParseval

/-!
## The open-loop harmonic equations of a forced signed pair
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Variation

variable {s T K C : ℝ} {x p f h v q l j : Path g} {u : Input g}
  {b r : H g} {J : Linearized P b r} {hg : Allowed g} {hp : Model P}

structure Piece (hg : Allowed g) (J : Linearized P b r) (s T : ℝ) (x p : Path g)
    (u : Input g) (f h : Path g) : Prop where
  order : s ≤ T
  control : MemLp u 2 (dt s T)
  forward : MemLp f 2 (dt s T)
  backward : MemLp h 2 (dt s T)
  state : ∃ v l, Derivatives s T x v l ∧ ∀ᵐ t ∂dt s T,
      v t-l t+J.Q (x t) = inject hg (u t)+f t
  dual : ∃ q j, Derivatives s T p q j ∧ ∀ᵐ t ∂dt s T,
      -q t-j t+J.Q (p t) = h t+J.M (x t)
 
structure Forced (hg : Allowed g) (J : Linearized P b r) (s T : ℝ) (x p : Path g)
    (u : Input g) (f h : Path g) : Prop extends Piece hg J s T x p u f h where
  trace : x s = 0 ∧ x T = 0 ∧ p s = 0 ∧ p T = 0

theorem Piece.cont (d : Piece hg J s T x p u f h) :
    ContinuousOn x (Icc s T) ∧ ContinuousOn p (Icc s T) := by
  obtain ⟨_,_,hx,_⟩ := d.state
  obtain ⟨_,_,hp,_⟩ := d.dual
  exact ⟨hx.primitive.continuous d.order,hp.primitive.continuous d.order⟩

theorem Forced.harmonic (d : Forced hg J s T x p u f h) (ν : ℝ) :
    Harmonic J ν
      (inject hg (moment s T (cw ν) u)+moment s T (cw ν) f)
      (inject hg (moment s T (sw ν) u)+moment s T (sw ν) f)
      (moment s T (cw ν) x) (moment s T (sw ν) x) ∧
    Harmonic J (-ν)
      (moment s T (cw ν) h + J.M (moment s T (cw ν) x))
      (moment s T (sw ν) h + J.M (moment s T (sw ν) x))
      (moment s T (cw ν) p) (moment s T (sw ν) p) := by
  obtain ⟨v,l,hx,he⟩ := d.state
  obtain ⟨q,j,hp,hh⟩ := d.dual
  obtain ⟨h₁,h₂,h₃,h₄⟩ := d.trace
  let B := (inject hg).toContinuousLinearMap
  have hu : MemLp (fun t => B (u t)) 2 (dt s T) := B.comp_memLp' d.control
  have hm := dt_memLp d.cont.1 2
  have hM : MemLp (fun t => J.M (x t)) 2 (dt s T) := J.M.comp_memLp' hm
  have hi := transform_graph (D := J) hx hg d.order h₁ h₂ ν 1
    (fun t => B (u t)+f t) (he.mono fun t ht => by rw [one_smul]; exact ht.symm)
  have hj := transform_graph (D := J) hp hg d.order h₃ h₄ ν (-1)
    (fun t => h t + J.M (x t)) (hh.mono fun t ht => by rw [neg_one_smul]; exact ht.symm)
  rw [one_mul,moment_add (cw_cont _) hu d.forward,moment_add (sw_cont _) hu d.forward,
    moment_clm (cw_cont _) d.control,moment_clm (sw_cont _) d.control] at hi
  rw [neg_one_mul,moment_add (cw_cont _) d.backward hM,
    moment_add (sw_cont _) d.backward hM,
    moment_clm (cw_cont _) hm,moment_clm (sw_cont _) hm] at hj
  exact ⟨hi,hj⟩

theorem gradient_moment {φ : ℝ → ℝ} (hg : Allowed g) (hφ : Continuous φ)
    (hu : MemLp u 2 (dt s T)) (hp : MemLp p 2 (dt s T)) :
    moment s T φ (controlGradient hg u p) =
      mismatch hg (moment s T φ u) (moment s T φ p) := by
  let B : H g →L[ℝ] U g := cut (du_le_dx hg)
  have hc : MemLp (fun t => B (p t)) 2 (dt s T) := B.comp_memLp' hp
  change moment s T φ (fun t => u t + B (p t)) = moment s T φ u + B (moment s T φ p)
  rw [moment_add hφ hu hc,moment_clm hφ hp]

end Variation

end HeatRigidity
