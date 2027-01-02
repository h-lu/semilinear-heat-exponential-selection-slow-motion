module

public import RigidityProof.Definitions

/-!
## Squared product distance, dissipated cost and unit observations
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b : H g} {a : U g} {T l r s t : ℝ} {u : Input g} {y : Path g}

theorem pairDistSq_nonneg (P : Problem g) (x : H g) (a : U g) : 0 ≤ pairDistSq P x a :=
  Real.sInf_nonneg fun _ ⟨_,_,he⟩ => he ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pairDistSq_le (hb : (b,a) ∈ optima P) (x : H g) (v : U g) :
    pairDistSq P x v ≤ ‖x-b‖ ^ 2 + ‖v-a‖ ^ 2 :=
  csInf_le ⟨0,fun _ ⟨_,_,he⟩ => he ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
    ⟨_,hb,rfl⟩

theorem state_le_pairDistSq (hp : Model P) (x : H g) (a : U g) :
    Metric.infDist x (wells P) ^ 2 ≤ pairDistSq P x a := by
  apply le_csInf (hp.optima_nonempty.image _)
  rintro _ ⟨⟨b,v⟩,hb,rfl⟩
  have he := Metric.infDist_le_dist_of_mem (x := x) (mem_wells_iff.mpr ⟨v,hb⟩)
  rw [dist_eq_norm] at he
  exact (pow_le_pow_left₀ Metric.infDist_nonneg he 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem pairDistSq_cont (hp : Model P) :
    Continuous (fun z : H g × U g => pairDistSq P z.1 z.2) := by
  apply hp.optima_compact.continuous_sInf (f := fun (z w : H g × U g) =>
    ‖z.1-w.1‖^2 + ‖z.2-w.2‖^2)
  change Continuous (fun z : (H g × U g) × (H g × U g) =>
    ‖z.1.1-z.2.1‖^2 + ‖z.1.2-z.2.2‖^2)
  fun_prop

theorem dissipation_integrable (hp : Model P) (hy : Heat P T x u y) :
    Integrable (fun t => pairDistSq P (y t) (u t)) (dt 0 T) := by
  obtain ⟨⟨b,a⟩,hb⟩ := hp.optima_nonempty
  have hm := dt_memLp hy.2.2.1 2
  apply ((norm_sq_integrable (hm.sub (memLp_const b))).add
    (norm_sq_integrable (hy.2.1.sub (memLp_const a)))).mono'
  · have hmz := hm.aestronglyMeasurable.prodMk hy.2.1.aestronglyMeasurable
    have hs := (pairDistSq_cont hp).comp_aestronglyMeasurable hmz
    exact hs
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (pairDistSq_nonneg P _ _)]
  exact pairDistSq_le hb _ _

theorem dissipation_nonneg (P : Problem g) (y : Path g) (u : Input g) (s t : ℝ) :
    0 ≤ dissipation P y u s t := integral_nonneg fun _ => pairDistSq_nonneg _ _ _

theorem dissipation_mono (hp : Model P) (hy : Heat P T x u y)
    (hl : 0 ≤ l) (hs : l ≤ s) (ht : t ≤ r) (hr : r ≤ T) :
    dissipation P y u s t ≤ dissipation P y u l r :=
  integral_mono_measure (dt_mono hs ht) (Eventually.of_forall fun _ => pairDistSq_nonneg _ _ _)
    ((dissipation_integrable hp hy).mono_measure (dt_mono hl hr))

theorem dissipation_add (hp : Model P) (hy : Heat P T x u y)
    (hl : 0 ≤ l) (hs : l ≤ s) (hr : s ≤ r) (ht : r ≤ T) :
    dissipation P y u l s + dissipation P y u s r = dissipation P y u l r :=
  dt_integral_add hs hr ((dissipation_integrable hp hy).mono_measure (dt_mono hl ht))

theorem dist_memLp (P : Problem g) (hy : ContinuousOn y (Icc s t)) :
    MemLp (fun t => Metric.infDist (y t) (wells P)) 2 (dt s t) :=
  dt_memLp ((Metric.continuous_infDist_pt _).comp_continuousOn hy) 2

theorem window_nonneg (P : Problem g) (y : Path g) (l : ℕ) : 0 ≤ window P y l :=
  integral_nonneg fun _ => Metric.infDist_nonneg

theorem window_sq_le (hp : Model P) (hy : Heat P T x u y)
    {j : ℕ} (hj : (j:ℝ) + 1 ≤ T) :
    window P y j ^ 2 ≤ dissipation P y u j (j+1) := by
  have hm := dist_memLp P (hy.2.2.1.mono (Icc_subset_Icc (Nat.cast_nonneg j) hj))
  have hi := integral_sq_le hm
  simp only [dt_univ (le_add_of_nonneg_right zero_le_one),add_sub_cancel_left,
    one_mul,Real.norm_eq_abs,sq_abs] at hi
  exact hi.trans (integral_mono hm.integrable_sq
    ((dissipation_integrable hp hy).mono_measure (dt_mono (Nat.cast_nonneg _) hj))
    (fun _ => state_le_pairDistSq hp _ _))

end HeatRigidity
