module

public import RigidityProof.PhaseClosed

/-!
## Calibrated half lines with the exact supporting price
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

variable {W : H g → ℝ} {T R S C s t : ℝ} {x b : H g} {hp : Model P}
  {U : ℕ → Input g} {Y Z : ℕ → Path g} {D : ℕ → ℝ} {A : ℕ → H g}
  {X : ℝ → E g}

/-- Calibration of the state on every finite prefix. The PDE for both
components uses the signed optimal feedback through `field`. -/
structure Ray (hp : Model P) (W : H g → ℝ) (S : ℝ) (x : H g) (X : ℝ → E g) : Prop where
  arc : Arc 0 (Ici 0) X (field hp ∘ X)
  initial : (X 0).1 = x
  bounded : ∀ t : ℝ, 0 ≤ t → X t ∈ box g S
  prefix_cal : ∀ T : ℝ, 0 ≤ T →
    ∃ u y, Calibrated P W T x u y ∧ EqOn y (firstPart X) (Icc 0 T)

theorem from_optimizers (hp : Model P) (hw : ValueLimit P W)
    (hx : Tendsto A atTop (𝓝 x)) (hD : Tendsto D atTop atTop)
    (he : ∀ i, ‖A i‖ ≤ R ∧ Optimal P (D i) (A i) (U i) (Y i) ∧
      System hp (D i) (A i) (U i) (Y i) (Z i) S)
    (hl : OnIntervals (Ici 0) (fun i => phase (Y i) (Z i)) X) : Ray hp W S x X := by
  have hi (T : ℝ) (hT : 0 ≤ T) : Arc 0 (Icc 0 T) X (field hp ∘ X) ∧
      ∀ t ∈ Icc 0 T, X t ∈ box g S := by
    apply arc_field_limit hp (hl hT Icc_subset_Ici_self)
    filter_upwards [hD.eventually (eventually_ge_atTop T)] with i hi
    exact ⟨(closed_system (he i).2.2).mono (Icc_subset_Icc le_rfl hi),
      fun t ht => phase_mem (he i).2.2 ⟨ht.1,ht.2.trans hi⟩⟩
  refine ⟨half_arc (fun T hT => (hi T hT).1),?_,fun t ht => (hi t ht).2 _ (right_mem_Icc.mpr ht),?_⟩
  · exact tendsto_nhds_unique (hl.pointwise (mem_Ici.mpr le_rfl)).fst_nhds
      (hx.congr' (Eventually.of_forall fun i => (he i).2.2.state.2.2.2.1.symm))
  intro T hT
  obtain ⟨u,y,hy,σ,hσ,h⟩ := optimal_window (U := U) (Y := Y) (R := R) hp hw hT hx hD (by
    filter_upwards [hD.eventually (eventually_ge_atTop T)] with i hi
    exact ⟨(he i).1,hi,(he i).2.1⟩)
  exact ⟨u,y,hy,fun t ht => tendsto_nhds_unique (h.tendsto_at ht)
    ((hl.subseq hσ).pointwise ht.1).fst_nhds⟩

theorem ray_exists (hp : Model P) (hw : ValueLimit P W) (hR : 0 ≤ R) :
    ∃ S C : ℝ, 0 ≤ S ∧ ∀ x, BoundedBy x R →
      ∃ X, Ray hp W S x X ∧ SupportsAt W R x (-(X 0).2) C ∧
      ∃ D U Y, ∃ Z : ℕ → Path g, optimizing P x D U Y ∧
        (∀ i, System hp (D i) x (U i) (Y i) (Z i) S) ∧
        OnIntervals (Ici 0) (fun i => phase (Y i) (Z i)) X := by
  obtain ⟨S,C,hS,hs⟩ := hp.optimal_support hR
  refine ⟨S,C,hS,fun x hx => ?_⟩
  obtain ⟨D,U,Y,hD,hy⟩ := optimizing_exists hp x
  choose Z hz hv using fun i => hs hx (hy i).2
  have he (i) := And.intro hx.norm_le (And.intro (hy i).2 (hz i))
  obtain ⟨σ,hσ,X,hl⟩ := phase_subseq hp hw tendsto_const_nhds hD he
  have ht := hD.comp hσ.tendsto_atTop
  refine ⟨X,from_optimizers hp hw tendsto_const_nhds ht (fun i => he (σ i)) hl,?_,
    D ∘ σ,U ∘ σ,Y ∘ σ,Z ∘ σ,⟨ht,fun i => hy _⟩,fun i => hz _,hl⟩
  intro c hc
  have hi := ((hl.pointwise (mem_Ici.mpr le_rfl)).snd_nhds.neg.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := c-x))).add_const (C*‖c-x‖^2)
  refine le_of_tendsto_of_tendsto ((hw.diff_limit x c).comp ht) hi ?_
  filter_upwards with i
  simpa only [Function.comp_apply,phase,neg_neg] using hv (σ i) c hc

end Hamilton

end HeatRigidity
