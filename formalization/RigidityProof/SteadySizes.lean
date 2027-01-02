module

public import RigidityProof.WellGraph

/-!
## Attainment of the stationary radii in §3.3 and Appendix B.2
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x y : H g} {R : ℝ}

theorem mem_top (hx : BoundedBy x R) : MemLp (⇑x) ∞ (dx g) :=
  memLp_top_of_bound (Lp.stronglyMeasurable x).aestronglyMeasurable R
    (by simpa only [BoundedBy,Real.norm_eq_abs] using hx)

theorem supSize_bound (hx : MemLp (⇑x) ∞ (dx g)) : BoundedBy x (supSize x) := by
  unfold supSize
  rw [eLpNorm_exponent_top hx.aestronglyMeasurable]
  have hf := hx.ne
  rw [eLpNorm_exponent_top hx.aestronglyMeasurable] at hf
  filter_upwards [ae_le_eLpNormEssSup (μ := dx g) (f := ⇑x)] with ξ h
  simpa only [← ofReal_norm,ENNReal.toReal_ofReal (abs_nonneg _),Real.norm_eq_abs] using ENNReal.toReal_mono hf h

theorem supSize_le (hR : 0 ≤ R) (hx : BoundedBy x R) : supSize x ≤ R := by
  unfold supSize
  rw [eLpNorm_exponent_top (Lp.stronglyMeasurable x).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hR (eLpNormEssSup_le_of_ae_bound
    (by simpa only [BoundedBy,Real.norm_eq_abs] using hx))

theorem supSize_nonneg (x : H g) : 0 ≤ supSize x := ENNReal.toReal_nonneg

/-- L∞ version, used only at spatially bounded arguments. -/
def spatial (x : H g) : Lp ℝ ∞ (dx g) :=
  if h : MemLp (⇑x) ∞ (dx g) then h.toLp _ else 0

theorem spatial_ae (hx : MemLp (⇑x) ∞ (dx g)) : ⇑(spatial x) =ᵐ[dx g] ⇑x := by
  rw [spatial,dite_eq_left hx]
  exact hx.coeFn_toLp

theorem spatial_norm (hx : MemLp (⇑x) ∞ (dx g)) : ‖spatial x‖ = supSize x := by
  rw [Lp.norm_def, eLpNorm_congr_ae (spatial_ae hx)]
  rfl

theorem spatial_sub (hx : MemLp (⇑x) ∞ (dx g)) (hy : MemLp (⇑y) ∞ (dx g)) :
    eLpNorm (fun ξ => x ξ - y ξ) ∞ (dx g) = ENNReal.ofReal ‖spatial x - spatial y‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).ne]
  apply eLpNorm_congr_ae
  filter_upwards [spatial_ae hx,spatial_ae hy,Lp.coeFn_sub (spatial x) (spatial y)]
    with ξ ha hb hc
  simp only [ha,hb,hc,Pi.sub_apply]

theorem spatial_cont_graph {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → H g}
    (hg : Allowed g) (hf : ContinuousOn f s) (hl : ContinuousOn (lap ∘ f) s)
    (hd : ∀ x ∈ s, Dirichlet (f x) (lap (f x))) :
    ContinuousOn (spatial ∘ f) s := by
  intro b hb
  have hc := ((hf b hb).sub (continuousWithinAt_const (b := f b))).norm
  have ha := ((hl b hb).sub (continuousWithinAt_const (b := lap (f b)))).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun c => smoothSize g ‖f c - f b‖ ‖lap (f c) - lap (f b)‖) _ (𝓝 0) by
      simpa [smoothSize] using (hc.tendsto.add (ha.tendsto.const_mul 10)).const_mul (nashFactor g))
  filter_upwards [self_mem_nhdsWithin] with c h
  dsimp only [Function.comp_apply]
  have he := ((hd c h).sub (hd b hb)).bounded hg
  have hn := nashFactor_pos g
  have hr : 0 ≤ smoothSize g ‖f c - f b‖ ‖lap (f c) - lap (f b)‖ := by
    unfold smoothSize; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ← spatial_sub (mem_top ((hd c h).bounded hg))
    (mem_top ((hd b hb).bounded hg))]
  exact he.eLp

theorem spatial_well_cont (hp : Model P) : ContinuousOn spatial (wells P) :=
  spatial_cont_graph (f := id) hp.geometry continuousOn_id (well_lap_cont hp)
    (fun _ hb => well_dirichlet hb)

theorem spatial_price_cont (hp : Model P) :
    ContinuousOn (spatial ∘ steadyPrice P) (wells P) :=
  spatial_cont_graph hp.geometry (steadyPrice_cont hp) (price_lap_cont hp)
    (fun _ hb => price_dirichlet hp hb)

theorem well_mem_top (hp : Model P) (hx : x ∈ wells P) : MemLp (⇑x) ∞ (dx g) :=
  mem_top (well_bound hp hx)

theorem price_mem_top (hp : Model P) (hx : x ∈ wells P) :
    MemLp (⇑(steadyPrice P x)) ∞ (dx g) :=
  mem_top ((price_dirichlet hp hx).bounded hp.geometry)

def energyLength (x : H g) := Real.sqrt (-⟪x,lap x⟫_ℝ)

theorem length_eq {G : Gradient g} (hz : ZeroTrace x G) {h : H g} (hd : Dirichlet x h) :
    gradientLength G = energyLength x := by
  obtain ⟨J,D,hJ,hD,rfl⟩ := hd
  have he : J = G := funext fun i => (hJ.1 i).unique (hz.1 i)
  subst J
  unfold gradientLength energyLength
  rw [lap_eq (show Dirichlet x (∑ i, D i i) from ⟨_,_,hJ,hD,rfl⟩),green hz hD,neg_neg]
  simp only [real_inner_self_eq_norm_sq]

theorem well_energy_cont (hp : Model P) : ContinuousOn energyLength (wells P) :=
  (continuousOn_id.inner (𝕜 := ℝ) (well_lap_cont hp)).neg.sqrt

theorem steadySizes_eq (hp : Model P) :
    steadySizes P = (fun b => energyLength b + ‖spatial b‖ + ‖steadyInput P b‖) '' wells P := by
  ext r
  constructor
  · rintro ⟨b,u,G,hu,hG,rfl⟩
    have hb := mem_wells_iff.mpr ⟨u,hu⟩
    exact ⟨b,hb,by dsimp only; rw [steadyInput_eq hp hu,spatial_norm (well_mem_top hp hb),
      length_eq hG (well_dirichlet hb)]⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨G,D,hG,_⟩ := well_dirichlet hb
  exact ⟨b,_,G,steadyInput_mem hb,hG,by dsimp only; rw [length_eq hG (well_dirichlet hb),
    spatial_norm (well_mem_top hp hb)]⟩

theorem adjointSizes_eq (hp : Model P) :
    adjointSizes P = (fun b => ‖spatial (steadyPrice P b)‖ + ‖steadyPrice P b‖ +
      ‖steadyInput P b‖) '' wells P := by
  ext r
  constructor
  · rintro ⟨b,u,p,ht,rfl⟩
    have hb := mem_wells_iff.mpr ⟨u,ht.1⟩
    exact ⟨b,hb,by dsimp only; rw [steadyInput_eq hp ht.1,spatial_norm (price_mem_top hp hb),
      steadyPrice_eq hp ht.2.1]⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨b,_,_,steadyTriple hp hb,by dsimp only; rw [spatial_norm (price_mem_top hp hb)]⟩

theorem steadySizes_max (hp : Model P) :
    IsGreatest (steadySizes P) (sSup (steadySizes P)) := by
  rw [steadySizes_eq hp]
  have hc := ((well_energy_cont hp).add (spatial_well_cont hp).norm).add (steadyInput_cont hp).norm
  exact (hp.wells_compact.image_of_continuousOn hc).isGreatest_sSup
    (hp.wells_nonempty.image _)

theorem adjointSizes_max (hp : Model P) :
    IsGreatest (adjointSizes P) (sSup (adjointSizes P)) := by
  rw [adjointSizes_eq hp]
  have hc := ((spatial_price_cont hp).norm.add (steadyPrice_cont hp).norm).add
    (steadyInput_cont hp).norm
  exact (hp.wells_compact.image_of_continuousOn hc).isGreatest_sSup
    (hp.wells_nonempty.image _)

theorem steadySizes_nonneg (hp : Model P) : 0 ≤ sSup (steadySizes P) := by
  obtain ⟨_,_,_,_,_,he⟩ := (steadySizes_max hp).1
  rw [he]; unfold gradientLength supSize; positivity

theorem adjointSizes_nonneg (hp : Model P) : 0 ≤ sSup (adjointSizes P) := by
  obtain ⟨_,_,_,_,he⟩ := (adjointSizes_max hp).1
  rw [he]; unfold supSize; positivity

end HeatRigidity
