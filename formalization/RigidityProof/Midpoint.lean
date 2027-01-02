module

public import RigidityProof.Endpoints

/-!
## Consequences for every choice of nearest midpoint labels
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {k : ℕ} {R K μ t : ℝ} {x c : H g} {T : ℕ → ℝ} {u : ℕ → Input g}
  {y : ℕ → Path g} {φ : H g → ℝ} {Γ : Path g}

theorem layers_zero (hT : Tendsto T atTop atTop) (hμ : 0 < μ) (K : ℝ) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun j => layers K μ 0 (T j) (T j*t)) atTop (𝓝 0) := by
  have h₁ := (exp_neg_tendsto hμ).comp (hT.atTop_mul_const ht.1)
  have h₂ := (exp_neg_tendsto hμ).comp (hT.atTop_mul_const (sub_pos.mpr ht.2))
  simp only [layers,sub_zero]
  simpa only [Function.comp_def,mul_sub,mul_one,zero_add,mul_zero] using (h₁.add h₂).const_mul K

theorem selected.constant_path (he : selected P x K μ) (hK : 0 < K) (hμ : 0 < μ)
    (ho : optimizing P x T u y) (hc : ContinuousOn Γ (Icc 0 1)) (h : stateLimit T y Γ) :
    EqOn Γ (fun _ => Γ (1/2)) (Icc 0 1) := by
  choose b hb ha using fun n => he _ (ho.2 n).1 _ _ (ho.2 n).2
  have hl (s : ℝ) (hs : s ∈ Ioo 0 1) : Tendsto b atTop (𝓝 (Γ s)) := by
    have ht := (layers_zero ho.1 hμ K hs).mul_const ‖ones g‖
    rw [zero_mul] at ht
    refine trace_to_well (Switch.Spectral.OnIntervals.pointwise h hs) ht ?_
    intro j
    obtain ⟨_,_,_,_,hh⟩ := ha j
    rw [dist_eq_norm]
    exact (hh.state hK.le ⟨mul_nonneg (ho.2 j).1.le hs.1.le,
      mul_le_of_le_one_right (ho.2 j).1.le hs.2.le⟩).norm_le
  have hi : EqOn Γ (fun _ => Γ (1/2)) (Ioo 0 1) := fun s hs =>
    tendsto_nhds_unique (hl s hs) (hl _ ⟨by norm_num,by norm_num⟩)
  exact hi.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])

theorem succeeds.of_selected (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hK : 0 < K) (hμ : 0 < μ) (he : selected P x K μ) :
    matched P k φ R x ∧ midpointLimits P x (entranceLabels P k φ R x ∩ exitLabels P k φ) := by
  have hh {T u y} (ho : optimizing P x T u y) :
      ∃ b ∈ entranceLabels P k φ R x ∩ exitLabels P k φ,
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun j => y (σ j) (T (σ j)/2)) atTop (𝓝 b) := by
    obtain ⟨σ,Γ,a,hσ,l⟩ := hs.extract hp hx ho
    have hi := he.constant_path hK hμ l.opt l.cont l.state
    obtain ⟨hl,hr⟩ := l.labels hp hs hx
    rw [hi (left_mem_Icc.mpr zero_le_one)] at hl
    rw [hi (right_mem_Icc.mpr zero_le_one)] at hr
    refine ⟨_,⟨hl,hr⟩,σ,hσ,?_⟩
    simpa only [Function.comp_apply,mul_one_div] using Switch.Spectral.OnIntervals.pointwise
      l.state (show (1/2:ℝ) ∈ Ioo 0 1 from ⟨by norm_num,by norm_num⟩)
  constructor
  · obtain ⟨_,_,_,ho⟩ := optimizing_exists hp x
    obtain ⟨b,hb,_⟩ := hh ho
    exact ⟨b,hb⟩
  intro T u y ho b hb c hc
  obtain ⟨d,hd,σ,hσ,ht⟩ := hh ho
  have hl : Tendsto (b ∘ σ) atTop (𝓝 d) := by
    refine trace_to_well ht (tendsto_iff_dist_tendsto_zero.mp ht) ?_
    intro j
    rw [Function.comp_apply,(hb _).2]
    exact Metric.infDist_le_dist_of_mem hd.1.1
  rw [tendsto_nhds_unique (hc.comp hσ.tendsto_atTop) hl]
  exact hd

theorem succeeds.midpoints (hs : succeeds P k φ) (hp : Model P) (hx : x ∈ initialBall g R)
    (hm : matched P k φ R x) :
    midpointLimits P x (entranceLabels P k φ R x ∩ exitLabels P k φ) := by
  obtain ⟨K,μ,hK,hμ,he⟩ := hs.selection hp (initial_nonneg hp.geometry hx)
  exact (hs.of_selected hp hx hK hμ (he _ hx hm)).2

theorem succeeds.one_iff (hs : succeeds P k φ) (hp : Model P) :
    OneWell P ↔ exitLabels P k φ = wells P := by
  refine ⟨fun ho => Set.Subset.antisymm (fun _ h => h.1) ?_,hs.one_of_all hp⟩
  intro b hb
  have hx := well_bound hp hb
  obtain ⟨K,μ,hK,hμ,he⟩ := ho _ (initial_nonneg hp.geometry hx)
  have h : selected P b K μ := fun T ht => he T ht _ hx
  obtain ⟨c,hc,hc'⟩ := (hs.of_selected hp hx hK hμ h).1
  rw [hs.single hp hb hx] at hc
  exact (Set.mem_singleton_iff.mp hc) ▸ hc'

end HeatRigidity
