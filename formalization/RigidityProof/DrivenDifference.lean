module

public import RigidityProof.TaylorMass

/-!
## Subtracting the free heat flow before applying zero-trace regularity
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

variable {G F u v p q f r : Path g} {δ μ ε τ : ℝ}

def adjusted (X Y : ℝ → E g) (u : Path g) (t : ℝ) := X t-Y t-(u t,0)

def remainder (hp : Model P) (b : H g) (X Y : ℝ → E g) (u G : Path g) (t : ℝ) :=
  nonlinear hp b X t - nonlinear hp b Y t + V hp b (u t,0) + (G t,0)

theorem difference_identity (hp : Model P) (b : H g) (X Y : ℝ → E g) (u G : Path g) (t : ℝ) :
    field hp (X t) - field hp (Y t) + (G t,0) =
      V hp b (adjusted X Y u t) + remainder hp b X Y u G t := by
  simp only [remainder,nonlinear,adjusted,map_sub]
  abel

theorem remainder_mem (hx : Driven hp S R X G) (hy : Driven hp S R Y 0)
    (hu : ContinuousOn u (Icc 0 R)) (b : H g) :
    MemLp (firstPart (remainder hp b X Y u G)) 2 (dt 0 R) ∧
    MemLp (lastPart (remainder hp b X Y u G)) 2 (dt 0 R) := by
  have hi : ContinuousOn (fun t =>
      nonlinear hp b X t - nonlinear hp b Y t + V hp b (u t,0)) (Icc 0 R) :=
    ((hx.taylor b).sub (hy.taylor b)).add ((V hp b).continuous.comp_continuousOn
      (hu.prodMk continuousOn_const))
  exact ⟨(dt_memLp hi.fst 2).add hx.force,(dt_memLp hi.snd 2).add MemLp.zero⟩

theorem difference_piece (hx : Driven hp S R X G) (hy : Driven hp S R Y 0)
    (hu : LinearHeat R ((X 0).1-(Y 0).1) 0 u) (hb : b ∈ wells P) :
    let Z := adjusted X Y u
    let F := remainder hp b X Y u G
    Variation.Piece hp.geometry (jet hp b hb) 0 R (firstPart Z) (-lastPart Z)
      (Variation.feedback hp.geometry (-lastPart Z)) (firstPart F) (lastPart F) := by
  intro Z F
  have hi := (hx.heat.sub hy.heat).sub hu
  rw [sub_self] at hi
  obtain ⟨v,l,hv,he⟩ := hi.zero_strong hp.geometry
  obtain ⟨q,j,hq,hh⟩ := hx.back
  obtain ⟨q',j',hq',hh'⟩ := hy.back
  obtain ⟨hf,hg⟩ := remainder_mem hx hy hu.continuous b
  have hz : lastPart Z = lastPart X-lastPart Y :=
    funext fun t => by simp [Z,adjusted,lastPart]
  have hn : Derivatives 0 R (-lastPart Z) (-(q-q')) (-(j-j')) := by
    rw [hz]; exact (hq.sub hq').neg
  let B : H g →L[ℝ] U g := cut (du_le_dx hp.geometry)
  have h (t) : field hp (X t)-field hp (Y t)+(G t,0) =
      frame hp.geometry (jet hp b hb) (Z t) + F t := by
    rw [← V_eq hp hb]; exact difference_identity _ _ _ _ _ _ _
  refine ⟨hu.nonneg,dt_memLp (B.continuous.comp_continuousOn
    (hn.primitive.continuous hu.nonneg)).neg 2,hf,hg,⟨v,l,hv,?_⟩,_,_,hn,?_⟩
  · filter_upwards [he] with t ht
    have ht' := congrArg Prod.fst (h t)
    simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,add_zero] at ht
    simp only [Prod.fst_add,Prod.fst_sub,frame,blocks_apply] at ht'
    rw [ht,add_sub_right_comm,ht']
    simp only [firstPart,lastPart,Variation.feedback,Pi.neg_apply,map_neg,
      neg_neg,Switch.inside,← feedbackMap_apply,feedbackMap]
    abel
  filter_upwards [hh,hh'] with t ht ht'
  have h₂ := congrArg Prod.snd (h t)
  simp only [Prod.snd_add,Prod.snd_sub,frame,blocks_apply,add_zero] at h₂
  simp only [Pi.neg_apply,Pi.sub_apply,ht,ht',neg_neg,map_neg,lastPart,firstPart]
  rw [sub_sub_sub_comm, h₂]
  abel

end Hamilton

end HeatRigidity
