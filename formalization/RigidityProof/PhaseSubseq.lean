module

public import RigidityProof.PowerContinuation

/-!
## Compact extraction of both optimal variables up to the initial face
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

theorem uniform_phase {z y : Path g}
    (hy : TendstoUniformlyOn Y y atTop (Icc 0 T))
    (hz : TendstoUniformlyOn Z z atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun i => phase (Y i) (Z i)) (phase y z) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [hy ε hε,hz ε hε] with i hi hj t ht
  simpa only [phase,Prod.dist_eq,dist_neg_neg,max_lt_iff] using And.intro (hi t ht) (hj t ht)

theorem phase_subseq (hp : Model P) (hw : ValueLimit P W)
    (hx : Tendsto A atTop (𝓝 x)) (hD : Tendsto D atTop atTop)
    (he : ∀ i, ‖A i‖ ≤ R ∧ Optimal P (D i) (A i) (U i) (Y i) ∧
      System hp (D i) (A i) (U i) (Y i) (Z i) S) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ X,
      OnIntervals (Ici 0) ((fun i => phase (Y i) (Z i)) ∘ σ) X := by
  apply extract_intervals _ (fun n => Icc 0 ((n:ℝ)+1))
  · intro a b hab hi
    obtain ⟨n,hn⟩ := exists_nat_ge b
    exact ⟨n,Icc_subset_Icc (hi (left_mem_Icc.mpr hab)) (hn.trans (le_add_of_nonneg_right zero_le_one))⟩
  intro n σ hσ
  let T := (n:ℝ)+1
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hD.comp hσ.tendsto_atTop).eventually
    (eventually_ge_atTop (T+1)))
  let τ (i : ℕ) := i+m
  have hτ : StrictMono τ := strictMono_id.add_const _
  let ι := σ ∘ τ
  have hι : StrictMono ι := hσ.comp hτ
  have hh (i : ℕ) : T+1 ≤ D (ι i) := hm _ (Nat.le_add_left _ _)
  obtain ⟨u,y,_,κ,hκ,hy⟩ := optimal_window (U := U ∘ ι) (Y := Y ∘ ι) (R := R)
    hp hw (show 0 ≤ T+1 by positivity) (hx.comp hι.tendsto_atTop) (hD.comp hι.tendsto_atTop)
    (Eventually.of_forall fun i => ⟨(he _).1,hh i,(he _).2.1⟩)
  have hv (i) := (he (ι (κ i))).2.2
  have ha (i) : LocalAdjoint P (T+1) (Y (ι (κ i))) (Z (ι (κ i))) :=
    LocalAdjoint.restrict (hv i).adj.2.2 (hh _) (Set.eqOn_refl ..)
  obtain ⟨p,_,_,ρ,hρ,hp'⟩ := adjoint_subseq (S := S) (A := S) hp ha
    (fun i t ht => (hv i).stateBound _ ⟨ht.1,ht.2.trans (hh _)⟩)
    (fun i t ht => (hv i).adjBound _ ⟨ht.1,ht.2.trans (hh _)⟩)
    (fun t ht => hy.tendsto_at ht) ht (lt_add_one _)
  exact ⟨τ ∘ κ ∘ ρ,hτ.comp (hκ.comp hρ),phase y p,uniform_phase
    ((uniform_subseq hy hρ).mono (Icc_subset_Icc le_rfl (lt_add_one _).le)) hp'⟩

end Hamilton

end HeatRigidity
