module

public import RigidityProof.PhaseScale

/-!
## Uniform limits of the nonlinear right hand side on compact time intervals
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

variable {I : Set ℝ}

theorem uniform_of_moving {F : Type} [NormedAddCommGroup F] {U : ℕ → ℝ → F} {X : ℝ → F}
    (hi : IsCompact I) (h : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop →
      ∀ t : ℕ → ℝ, (∀ i, t i ∈ I) → ∀ s ∈ I, Tendsto t atTop (𝓝 s) →
        Tendsto (fun i => ‖U (σ i) (t i)-X (t i)‖) atTop (𝓝 0)) :
    TendstoUniformlyOn U X atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  rw [not_eventually] at hn
  have he := frequently_atTop.mp hn
  push Not at he
  choose σ hσ t ht he using he
  have hσ' : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  obtain ⟨s,hs,τ,hτ,hl⟩ := hi.tendsto_subseq ht
  have hi' := h (σ ∘ τ) (hσ'.comp hτ.tendsto_atTop) (t ∘ τ) (fun i => ht _) s hs hl
  obtain ⟨i,hi⟩ := (hi'.eventually (gt_mem_nhds hε)).exists
  have hv := he (τ i)
  rw [dist_comm,dist_eq_norm] at hv
  exact hv.not_gt hi

theorem moving {F : Type} [NormedAddCommGroup F] {U : ℕ → ℝ → F} {X : ℝ → F}
    (hu : TendstoUniformlyOn U X atTop I) (hc : ContinuousOn X I)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {t : ℕ → ℝ} (ht : ∀ᶠ i in atTop, t i ∈ I)
    {s : ℝ} (hs : s ∈ I) (hl : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i => U (σ i) (t i)) atTop (𝓝 (X s)) := by
  apply limit_close ((hc s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,ht⟩))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht,hσ.eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)] with i hi hv
  rw [dist_zero_right,norm_norm,← dist_eq_norm,dist_comm]
  exact hv _ hi

variable {B : ℕ → H g} {A : ℕ → ℝ} {U : ℕ → ℝ → E g} {Z : ℝ → E g}
  {R a δ : ℝ} {b : H g} {hp : Model P}

theorem force_cont (hp : Model P) (hc : ContinuousOn Z I)
    (h : ∀ t ∈ I, lift P b a (Z t) ∈ box g R) :
    ContinuousOn (force hp b a ∘ Z) I := by
  by_cases hz : a = 0
  · subst a
    simpa [Function.comp_def,force] using (V hp b).continuous.comp_continuousOn hc
  have hl : ContinuousOn (fun t => lift P b a (Z t)) I :=
    continuousOn_const.add ((continuousOn_const (c := a)).smul hc)
  have hf := (field_cont hp R).comp hl (fun t ht => h t ht)
  simp only [Function.comp_def,force,ite_eq_right hz]
  exact (continuousOn_const (c := a⁻¹)).smul (hf.sub continuousOn_const)

theorem arc_limit (hp : Model P) (hb : b ∈ wells P) (hl : Tendsto B atTop (𝓝 b))
    (hi : ∀ i, B i ∈ wells P) (ha : Tendsto A atTop (𝓝 a))
    (hA : ∀ i, 0 < A i) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hI : IsCompact I)
    (hu : TendstoUniformlyOn U Z atTop I)
    (h : ∀ᶠ i in atTop, Arc 0 I (U i) (force hp (B i) (A i) ∘ U i) ∧
      label P (B i) ∈ box g R ∧
      ∀ t ∈ I, lift P (B i) (A i) (U i t) ∈ box g R ∧ PairBound (U i t) δ) :
    Arc 0 I Z (force hp b a ∘ Z) ∧ ∀ t ∈ I, lift P b a (Z t) ∈ box g R := by
  have hx (t : ℝ) (ht : t ∈ I) : lift P b a (Z t) ∈ box g R :=
    (box_closed g R).mem_of_tendsto (lift_limit hp hb hl (Eventually.of_forall hi) ha
      (hu.tendsto_at ht)) (h.mono fun _ he => (he.2.2 t ht).1)
  have hc := hu.continuousOn (h.frequently.mono (fun i he => he.1.cont))
  refine ⟨Arc.limit (W := fun i => force hp (B i) (A i) ∘ U i) hp.geometry
    (h.mono fun _ he => he.1) hu (uniform_of_moving hI ?_),hx⟩
  intro σ hσ t ht s hs he
  have hv := moving hu hc hσ (Eventually.of_forall ht) hs he
  have hw := force_limit hp hb (hl.comp hσ) (Eventually.of_forall fun i => hi _) (ha.comp hσ)
    hv hR hδ ((hσ.eventually h).mono (fun i h => ⟨hA _,h.2.1,h.2.2 _ (ht i)⟩))
  have hz := (force_cont hp hc hx s hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall ht⟩)
  exact tendsto_zero_iff_norm_tendsto_zero.mp (by simpa only [Function.comp_def,sub_self] using hw.sub hz)

end Hamilton

end HeatRigidity
