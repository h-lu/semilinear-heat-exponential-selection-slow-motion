module

public import RigidityProof.ArcEstimates

/-!
## Small defects on a fixed interval starting close to a well
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton

namespace Coercive

variable {W : H g → ℝ} {A B C D S R L T M a d K s t δ μ ε τ η : ℝ}
  {x b c : H g} {hp : Model P} {X Y : ℝ → E g}
  {G y z p q : Path g} {u v : Input g}

theorem fixed_closed (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (hb : b ∈ wells P) (hc : Calibrated P W L b u y) (hL : 0 < L) :
    EqOn y (fun _ => b) (Icc 0 L) := by
  have h : EqOn y (fun _ => b) (Ioo 0 L) := fun t ht =>
    hc.fixed hp hw hm hb ((well_bound hp hb).mono (le_abs_self _)) (abs_nonneg _) ht.1.le ht.2
  exact h.of_subset_closure hc.state.2.2.1 continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hL.ne])

theorem low_defect (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (S : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {b x : H g} {u : Input g} {y : Path g},
      BoundedArc P S L x u y → b ∈ wells P → ‖x-b‖ ≤ δ →
      HeatSelection.defect P W u y 0 L ≤ δ → ∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ ε := by
  by_contra! hn
  choose B X U Y hy hb h₁ h₂ t ht h₃ using fun i => hn _ (Interpolation.mesh_pos i)
  obtain ⟨b,hb',σ,hσ,hb''⟩ := hp.wells_compact.tendsto_subseq hb
  have hx : Tendsto (X ∘ σ) atTop (𝓝 b) :=
    limit_close hb'' (squeeze_zero (fun _ => norm_nonneg _) (fun i => h₁ (σ i))
      (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop))
  obtain ⟨M,he⟩ := arc_cost hp S L
  obtain ⟨u,y,hc,τ,hτ,hl⟩ := hw.calibrated_subseq (V := U ∘ σ) (Y := Y ∘ σ) hp
    (fun i => (hy (σ i)).heat) hx (fun i => he (hy _))
    (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop) (fun i => h₂ (σ i))
  obtain ⟨i,hi,hj⟩ := ((Metric.tendstoUniformlyOn_iff.mp hl _ (half_pos hε)).and
    (Metric.tendsto_nhds.mp (hb''.comp hτ.tendsto_atTop) _ (half_pos hε))).exists
  let j := σ (τ i)
  have hu := hi (t j) (ht j)
  rw [fixed_closed hp hw hm hb' hc hL (ht j),dist_comm,dist_eq_norm] at hu
  rw [dist_comm,dist_eq_norm] at hj
  exact (h₃ j).not_ge ((norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    ((add_le_add hu.le hj.le).trans_eq (add_halves _)))

end Coercive

end HeatRigidity
