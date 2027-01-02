module

public import RigidityProof.Definitions

/-!
## The steady graph over the full compact set of minimizing states

We use the two actual elliptic equations. Compactness of S and uniqueness of the
input give continuity of the inverse of the state projection even on a continuum.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {b c p q h l : H g} {u v : U g} {R : ℝ}

def steadyInput (P : Problem g) (b : H g) : U g :=
  Classical.epsilon fun u => (b,u) ∈ optima P

def steadyPrice (P : Problem g) (b : H g) : H g :=
  Classical.epsilon (SteadyAdjoint P b)

def lap (x : H g) := Classical.epsilon (Dirichlet x)

theorem lap_eq (hd : Dirichlet b h) : lap b = h :=
  (Classical.epsilon_spec (show ∃ k, Dirichlet b k from ⟨_,hd⟩)).unique hd

theorem steadyInput_mem (hb : b ∈ wells P) : (b,steadyInput P b) ∈ optima P :=
  Classical.epsilon_spec (mem_wells_iff.mp hb)

theorem steadyInput_eq (hp : Model P) (hb : (b,u) ∈ optima P) : steadyInput P b = u :=
  (steadyInput_mem (mem_wells_iff.mpr ⟨_,hb⟩)).1.input_unique hb.1 hp.geometry

theorem steadyPrice_eq (hp : Model P) (hb : SteadyAdjoint P b p) : steadyPrice P b = p :=
  (Classical.epsilon_spec (show ∃ k, SteadyAdjoint P b k from ⟨_,hb⟩)).unique hb hp

theorem steadyTriple (hp : Model P) (hb : b ∈ wells P) :
    Triple P b (steadyInput P b) (steadyPrice P b) := by
  obtain ⟨a,r,ht⟩ := hp.triple hb
  rwa [steadyInput_eq hp ht.1,steadyPrice_eq hp ht.2.1]

theorem steadyInput_cont (hp : Model P) : ContinuousOn (steadyInput P) (wells P) := by
  let f : optima P → H g := fun z => z.1.1
  have : CompactSpace (optima P) := isCompact_iff_compactSpace.mp hp.optima_compact
  have hi : Function.Injective f := by
    rintro ⟨⟨b,u⟩,hu⟩ ⟨⟨c,v⟩,hv⟩ h
    change b = c at h
    subst c
    exact Subtype.ext (Prod.ext rfl (hu.1.input_unique hv.1 hp.geometry))
  have he := (show Continuous f from continuous_subtype_val.fst).isClosedEmbedding hi
  let F : wells P → optima P := fun x => ⟨(x.1,steadyInput P x.1),steadyInput_mem x.2⟩
  have hc : Continuous F := he.isEmbedding.continuous_iff.mpr continuous_subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hc).snd

theorem optimal_input_le (hp : Model P) (hb : (b,u) ∈ optima P) :
    ‖u‖ ≤ Real.sqrt (2*m P) :=
  Real.le_sqrt_of_sq_le ((div_le_iff₀' two_pos).mp
    ((hp.running_effort _ _).trans ((mem_optima_iff hp).mp hb).2.le))

def stateRadius (P : Problem g) :=
  smoothSize g (Real.sqrt (2*m P) / gap g) (Real.sqrt (2*m P))

theorem well_bound (hp : Model P) (hb : b ∈ wells P) : BoundedBy b (stateRadius P) :=
  (steadyInput_mem hb).1.bound hp (optimal_input_le hp (steadyInput_mem hb))

theorem well_dirichlet (hb : b ∈ wells P) : Dirichlet b (lap b) := by
  obtain ⟨_,hd,_⟩ := (steadyInput_mem hb).1
  rwa [lap_eq hd]

theorem well_lap_eq (hp : Model P) (hb : b ∈ wells P) :
    ∃ F, Reaction P b F ∧ lap b = F - inject hp.geometry (steadyInput P b) := by
  obtain ⟨h,F,hd,hF,he⟩ := (steady_iff_drift hp.geometry).mp (steadyInput_mem hb).1
  exact ⟨F,hF,by rw [lap_eq hd,he,sub_sub_cancel]⟩

theorem well_lap_cont (hp : Model P) : ContinuousOn lap (wells P) := by
  obtain ⟨C,hC⟩ := hp.reaction_lipschitz (stateRadius P)
  intro x hx
  obtain ⟨F,hF,he⟩ := well_lap_eq hp hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc := ((continuousWithinAt_id (x := x) (s := wells P)).sub
    (continuousWithinAt_const (b := x))).norm
  have hu := ((steadyInput_cont hp x hx).sub
    (continuousWithinAt_const (b := steadyInput P x))).norm
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun b => C*‖b-x‖ + ‖steadyInput P b - steadyInput P x‖) _ (𝓝 0) by
      simpa using (hc.tendsto.const_mul C).add hu.tendsto)
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨J,hJ,hj⟩ := well_lap_eq hp hb
  rw [he,hj,sub_sub_sub_comm,← map_sub]
  exact (norm_sub_le _ _).trans (add_le_add
    (hC (well_bound hp hb) (well_bound hp hx) hJ hF) (LinearIsometry.norm_map _ _).le)

theorem price_dirichlet (hp : Model P) (hb : b ∈ wells P) :
    Dirichlet (steadyPrice P b) (lap (steadyPrice P b)) := by
  obtain ⟨_,hd,_⟩ := (steadyTriple hp hb).2.1
  rwa [lap_eq hd]

theorem price_equations (hp : Model P) :
    ∃ (K : ℝ) (Q : Coefficient K), ∀ b ∈ wells P,
      lap (steadyPrice P b) = Q.act b (steadyPrice P b) - sourceField hp b := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient (stateRadius P)
  refine ⟨K,Q,fun b hb => lap_eq ((steadyAdjoint_iff hp Q ?_).mp (steadyTriple hp hb).2.1)⟩
  filter_upwards [well_bound hp hb] with ξ h using hQ _ h

theorem steadyPrice_cont (hp : Model P) : ContinuousOn (steadyPrice P) (wells P) := by
  obtain ⟨K,Q,hQ⟩ := price_equations hp
  intro x hx
  let d (b : H g) := sourceField hp b - sourceField hp x -
    (Q.act b (steadyPrice P x) - Q.act x (steadyPrice P x))
  have hd : Continuous d := ((sourceField_cont hp).sub continuous_const).sub
    ((Q.act_fixed _).sub continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun b => ‖d b‖ / gap g) _ (𝓝 0) by
      simpa [d] using (hd.norm.continuousWithinAt (s := wells P) (x := x)).tendsto.div_const (gap g))
  filter_upwards [self_mem_nhdsWithin] with b hb
  have h := (price_dirichlet hp hb).sub (price_dirichlet hp hx)
  rw [hQ b hb, hQ x hx, show Q.act b (steadyPrice P b) - sourceField hp b -
      (Q.act x (steadyPrice P x) - sourceField hp x) =
      Q.act b (steadyPrice P b - steadyPrice P x) - d b by rw [← Q.act_sub]; unfold d; abel] at h
  exact (le_div_iff₀' (gap_pos hp.geometry)).mpr (Q.gain hp.geometry h)

theorem price_lap_cont (hp : Model P) :
    ContinuousOn (fun b => lap (steadyPrice P b)) (wells P) := by
  obtain ⟨K,Q,hQ⟩ := price_equations hp
  apply ContinuousOn.congr _ (show EqOn _ (fun b => Q.act b (steadyPrice P b) -
    sourceField hp b) (wells P) from fun b hb => hQ b hb)
  exact (Q.continuous.comp_continuousOn
    (continuousOn_id.prodMk (steadyPrice_cont hp))).sub (sourceField_cont hp).continuousOn

end HeatRigidity
