module

public import RigidityProof.WindowPeak

/-!
## Passing from integer windows to an arbitrarily short centered interval
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Metric Interpolation Bounds
variable {T S K s t r a R L η : ℝ} {hp : Model P} {x : H g} {u : Input g} {y p : Path g}

theorem small_point (hy : Heat P T x u y) (hs : 0 ≤ s) (hst : s ≤ t)
    {l : ℕ} (hl : (l:ℝ) ≤ s) (ht : t ≤ (l:ℝ)+2) (hT : (l:ℝ)+2 ≤ T) :
    ∃ w ∈ Icc s t, (t-s)*infDist (y w) (wells P) ≤ window P y l + window P y (l+1) := by
  have hc := (continuous_infDist_pt (wells P)).comp_continuousOn hy.2.2.1
  obtain ⟨w,hw,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    (hc.mono (Icc_subset_Icc hs (ht.trans hT)))
  refine ⟨w,hw,?_⟩
  have hi := (dt_cont_int hc).mono_measure (dt_mono (Nat.cast_nonneg l) hT)
  change Integrable (fun v => infDist (y v) (wells P)) _ at hi
  unfold window
  push_cast
  rw [show (l:ℝ)+1+1 = (l:ℝ)+2 by ring,dt_integral_add (by linarith) (by linarith) hi]
  rw [← dt_univ hst,← smul_eq_mul,← integral_const]
  refine (integral_mono_ae (integrable_const _) (hi.mono_measure (dt_mono hl ht))
    ((dt_ae_closed s t).mono (fun v hv => he hv))).trans ?_
  exact integral_mono_measure (dt_mono hl ht)
    (Eventually.of_forall fun _ => infDist_nonneg) hi

namespace WindowPeak

variable {w : WindowPeak hp S}

theorem near_le (w : WindowPeak hp S) : ‖w.y w.c-w.b‖ ≤ w.amp := by
  rw [← dist_eq_norm,← w.near,← w.center]
  exact state_le_joint hp _ _

theorem small (h : w.width L) (hw : w.tiny L η) (hs : -L+2 ≤ s) (hst : s < t)
    (ht : t-s ≤ 1) (hu : t ≤ L-2) :
    ∃ r ∈ Icc s t, (t-s)*infDist (w.y (w.c+r)) (wells P) ≤ 2*η*w.amp := by
  have h₀ : 0 ≤ w.c+s := by linarith [h.1]
  let l := ⌊w.c+s⌋₊
  have hl : (l:ℝ) ≤ w.c+s := Nat.floor_le h₀
  have hl' : w.c+s < (l:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨r,hr,he⟩ := small_point (P := P) w.sys.state h₀ (t := w.c+t)
    (by linarith) hl (by linarith) (by linarith [h.2.1])
  refine ⟨r-w.c,⟨by linarith [hr.1],by linarith [hr.2]⟩,?_⟩
  rw [add_sub_cancel]
  rw [add_sub_add_left_eq_sub] at he
  linarith only [he,hw l ⟨by linarith,by linarith⟩,
    hw (l+1) (by push_cast; constructor <;> linarith)]

def flat (W : ℕ → WindowPeak hp S) : Prop :=
  (∀ L : ℝ, ∀ᶠ i in atTop, (W i).width L) ∧
    ∀ L η : ℝ, 0 < η → ∀ᶠ i in atTop, (W i).tiny L η

theorem flat_exists (hn : ¬recovers hp S K) (hK : 0 < K) :
    ∃ W : ℕ → WindowPeak hp S, flat W := by
  choose W hw he using select hn hK
  refine ⟨W,fun L => ?_,fun L η hη => ?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)] with i hi
    have hh := hw i
    exact ⟨by linarith [hh.1],by linarith [hh.2.1],
      fun _ ht => hh.2.2 _ (Icc_subset_Icc (by linarith) (by linarith) ht)⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L),
      mesh_tendsto.eventually (ge_mem_nhds hη)] with i hi hh
    intro l hl
    exact (he i l (Icc_subset_Icc (by linarith) (by linarith) hl)).trans
      (mul_le_mul_of_nonneg_right hh (W i).pos.le)

variable {W : ℕ → WindowPeak hp S} {σ : ℕ → ℕ}

theorem flat.subseq (h : flat W) (hσ : StrictMono σ) : flat (W ∘ σ) :=
  ⟨fun L => hσ.tendsto_atTop.eventually (h.1 L),
    fun L η hη => hσ.tendsto_atTop.eventually (h.2 L η hη)⟩

theorem flat.hit (h : flat W) (hs : s < t) (ht : t-s ≤ 1) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∃ r ∈ Icc s t,
      infDist ((W i).y ((W i).c+r)) (wells P) ≤ η*(W i).amp := by
  let L := max (-s) t + 2
  have ha : 0 < η*(t-s)/2 := by have := sub_pos.mpr hs; positivity
  filter_upwards [h.1 L,h.2 L _ ha] with i hi he
  obtain ⟨r,hr,hv⟩ := small hi he (show -L+2 ≤ s by unfold L; linarith [le_max_left (-s) t])
    hs ht (by unfold L; linarith [le_max_right (-s) t])
  exact ⟨r,hr,le_of_mul_le_mul_left (by linarith only [hv]) (sub_pos.mpr hs)⟩

end WindowPeak

end HeatRigidity
