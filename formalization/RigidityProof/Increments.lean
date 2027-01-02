module

public import RigidityProof.WeakMinimum
public import RigidityProof.Truncation

/-!
## Weak compactness of the constrained inputs and their restrictions

The variable radius is enforced almost everywhere. The restriction here is
U-valued and includes translation to [0,T].
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {D : Set ℝ} {C σ s T : ℝ} {a : U g} {u : Input g}

abbrev Incr (g : Geometry) (D : Set ℝ) := Lp (U g) 2 (volume.restrict D)

def increments (g : Geometry) (D : Set ℝ) (C σ : ℝ) : Set (Incr g D) :=
  {v | ∀ᵐ t ∂volume.restrict D, ‖v t‖ ≤ C * taper σ t}

def withBase (a : U g) (v : Incr g D) : Input g := fun t => a + v t

theorem withBase_fits {v : Incr g D} (hv : v ∈ increments g D C σ) (a : U g) :
    Fits D a C σ (withBase a v) := by
  refine ⟨aestronglyMeasurable_const.add (Lp.aestronglyMeasurable v),?_⟩
  simpa only [withBase,add_sub_cancel_left] using
    (show ∀ᵐ t ∂volume.restrict D, ‖v t‖ ≤ C * taper σ t from hv)

theorem Fits.obtain_increment (h : Fits D a C σ u) (hσ : 0 < σ) :
    ∃ v ∈ increments g D C σ, withBase a v =ᵐ[volume.restrict D] u := by
  have hv : MemLp (fun t => u t - a) 2 (volume.restrict D) :=
    (amp_mem hσ C D).mono' (h.1.sub aestronglyMeasurable_const) h.2
  refine ⟨hv.toLp _,?_,?_⟩
  · change ∀ᵐ t ∂volume.restrict D, ‖hv.toLp _ t‖ ≤ C * taper σ t
    filter_upwards [hv.coeFn_toLp,h.2] with t ht hu
    rwa [ht]
  filter_upwards [hv.coeFn_toLp] with t ht
  rw [withBase,ht,add_sub_cancel]

theorem increments_compact (g : Geometry) (D : Set ℝ) (hC : 0 ≤ C) (hσ : 0 < σ) :
    WeakCompact (increments g D C σ) := by
  constructor
  · refine ⟨0,?_⟩
    change ∀ᵐ t ∂volume.restrict D, ‖(0 : Incr g D) t‖ ≤ C * taper σ t
    filter_upwards [Lp.coeFn_zero (U g) 2 (volume.restrict D)] with t ht
    rw [ht,Pi.zero_apply,norm_zero]
    exact mul_nonneg hC (taper_pos _ _).le
  intro v hv
  have hm := amp_mem hσ C D
  have hn (n : ℕ) : ‖v n‖ ≤ ‖hm.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm.coeFn_toLp,hv n] with t ht he
    rw [ht,Real.norm_eq_abs]
    exact he.trans (le_abs_self _)
  obtain ⟨w,τ,hτ,hw⟩ := weak_subseq hn
  refine ⟨w,?_,τ,hτ,hw⟩
  have h' := hw.ae_mem (s := fun t => Metric.closedBall (0 : U g) (C * taper σ t))
    (fun _ => convex_closedBall _ _) (fun _ => Metric.isClosed_closedBall)
    (Eventually.of_forall fun n => (show ∀ᵐ t ∂volume.restrict D,
      ‖v (τ n) t‖ ≤ C * taper σ t from hv (τ n)).mono fun _ h =>
      mem_closedBall_zero_iff.mpr h)
  exact h'.mono fun _ h => mem_closedBall_zero_iff.mp h

theorem pull_mem (h : Icc s (s+T) ⊆ D) (v : Incr g D) :
    MemLp (offset s (⇑v)) 2 (dt 0 T) := by
  have hm : dt s (s+T) ≤ volume.restrict D := Measure.restrict_mono h le_rfl
  have he := dt_offset s 0 T
  rw [add_zero] at he
  exact ((Lp.memLp v).mono_measure hm).comp_measurePreserving he

theorem pull_ae {E : Type} {f k : ℝ → E} (h : Icc s (s+T) ⊆ D)
    (he : f =ᵐ[volume.restrict D] k) : offset s f =ᵐ[dt 0 T] offset s k := by
  have hm : dt s (s+T) ≤ volume.restrict D := Measure.restrict_mono h le_rfl
  have hd := dt_offset s 0 T
  rw [add_zero] at hd
  exact hd.quasiMeasurePreserving.ae (he.filter_mono (ae_mono hm))

def timePull (h : Icc s (s+T) ⊆ D) : Incr g D →L[ℝ] L2time 0 T (U g) :=
  LinearMap.mkContinuous
    { toFun := fun v => (pull_mem h v).toLp _
      map_add' := by
        intro v w
        apply Lp.ext
        apply (pull_mem h (v+w)).coeFn_toLp.trans
        apply (pull_ae h (Lp.coeFn_add v w)).trans
        exact ((pull_mem h v).coeFn_toLp.add (pull_mem h w).coeFn_toLp).symm.trans
          (Lp.coeFn_add _ _).symm
      map_smul' := by
        intro c v
        apply Lp.ext
        apply (pull_mem h (c • v)).coeFn_toLp.trans
        apply (pull_ae h (Lp.coeFn_smul c v)).trans
        apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
        filter_upwards [(pull_mem h v).coeFn_toLp] with t ht
        simp [offset] at ht ⊢
        rw [ht] }
    1 (by
      intro v
      rw [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      change ‖(pull_mem h v).toLp _‖ ^ 2 ≤ _
      rw [norm_sq_toLp,norm_sq_L2]
      unfold offset
      rw [offset_integral (fun t => ‖v t‖ ^ 2),add_zero]
      exact integral_mono_measure (Measure.restrict_mono h le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _) (norm_sq_integrable (Lp.memLp _)))

def localInput (h : Icc s (s+T) ⊆ D) (a : U g) (v : Incr g D) : L2time 0 T (U g) :=
  Lp.constL 2 (dt 0 T) ℝ a + timePull h v

theorem localInput_ae (h : Icc s (s+T) ⊆ D) (a : U g) (v : Incr g D) :
    ⇑(localInput h a v) =ᵐ[dt 0 T] offset s (withBase a v) := by
  rw [localInput,Lp.constL_apply]
  exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_const _ _ _).add (pull_mem h v).coeFn_toLp)

end HeatRigidity
