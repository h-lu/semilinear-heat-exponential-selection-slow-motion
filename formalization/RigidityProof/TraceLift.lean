module

public import RigidityProof.Scales

/-!
## Closedness of Dirichlet energy balls in the state topology
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {R : ℝ} {x : H g}

abbrev GradHilbert (g : Geometry) := PiLp 2 (fun _ : Fin g.n => H g)
abbrev TraceHilbert (g : Geometry) := WithLp 2 (H g × GradHilbert g)

theorem trace_closed {y : ℕ → H g} {G : ℕ → Gradient g}
    (hy : Tendsto y atTop (𝓝 x)) (hz : ∀ n, ZeroTrace (y n) (G n))
    (hb : ∀ n, gradientLength (G n) ≤ R) :
    ∃ F : Gradient g, ZeroTrace x F ∧ gradientLength F ≤ R := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin g.n => H g)
  let d := WithLp.prodContinuousLinearEquiv 2 ℝ (H g) (GradHilbert g)
  let w (n : ℕ) := d.symm (y n,e.symm (G n))
  have hn (n : ℕ) : ‖e.symm (G n)‖ ≤ R := by
    have h : ‖e.symm (G n)‖ = gradientLength (G n) := by
      rw [← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
      rfl
    exact h.le.trans (hb n)
  obtain ⟨M,hM⟩ := (weak_of_strong hy).bounded
  have hh (n : ℕ) : ‖w n‖ ≤ Real.sqrt (M^2+R^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hn n) 2)
  obtain ⟨v,σ,hσ,hv⟩ := weak_subseq hh
  let L : TraceHilbert g →L[ℝ] H g := (ContinuousLinearMap.fst ℝ _ _).comp d.toContinuousLinearMap
  let D : TraceHilbert g →L[ℝ] GradHilbert g :=
    (ContinuousLinearMap.snd ℝ _ _).comp d.toContinuousLinearMap
  have he : L v = x := (hv.map L).unique (weak_of_strong (hy.comp hσ.tendsto_atTop))
  let F := (L.prod (e.toContinuousLinearMap.comp D))
  have hmem : F v ∈ (testPairs g).topologicalClosure :=
    hv.mem (s := F ⁻¹' ↑(testPairs g).topologicalClosure)
      ((testPairs g).topologicalClosure.convex.linear_preimage F.toLinearMap)
      ((testPairs g).isClosed_topologicalClosure.preimage F.continuous)
      (Eventually.of_forall fun n => trace_iff.mp (hz (σ n)))
  change (L v,e (D v)) ∈ _ at hmem
  rw [he] at hmem
  refine ⟨_,trace_iff.mpr hmem,?_⟩
  have hnorm := (hv.map D).norm_le (R := R) (Eventually.of_forall fun n => hn (σ n))
  rw [← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2] at hnorm
  exact hnorm

theorem trace_of_envelope (hp : Model P) (hR : 0 ≤ R)
    (hb : ∀ {ε : ℝ} (he : 0 < ε), 2*envelope hp he x ≤ R^2) :
    ∃ G : Gradient g, ZeroTrace x G ∧ gradientLength G ≤ R := by
  let q (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have hc := resolve_close hp hq tendsto_one_div_add_atTop_nhds_zero_nat
    (a := fun _ => x) (M := R^2/2) (fun n => by linarith only [hb (hq n)])
  have hx : Tendsto (fun n => resolve hp (hq n) x) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hc
  choose G hG h using fun n => envelope_gradient hp (hq n) x
  apply trace_closed hx hG
  intro n
  exact Real.sqrt_le_iff.mpr ⟨hR,(le_add_of_nonneg_right
    (mul_nonneg (hq n).le (sq_nonneg _))).trans ((h n).trans (hb _))⟩

end HeatRigidity
