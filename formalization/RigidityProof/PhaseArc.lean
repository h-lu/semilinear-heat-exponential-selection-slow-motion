module

public import RigidityProof.PhaseField

/-!
## The exact integral equation of the two signed components on every interior time interval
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

variable {R S s t T : ℝ} {hp : Model P} {x b p v l q j F : H g}
  {u : Input g} {y z : Path g} {X f : ℝ → E g} {V : Mat g}

theorem graph_zero {a b : E g} :
    Graph 0 a b ↔ Dirichlet a.1 b.1 ∧ Dirichlet a.2 (-b.2) := by
  simp [Graph]

theorem equation (hp : Model P) (hx : BoundedBy x R)
    (hy : Dirichlet x l) (hf : Reaction P x F)
    (he : v-l+F = -feedbackMap hp.geometry p)
    (hz : Dirichlet p j)
    (ha : ∀ᵐ ξ ∂dx g, -q ξ-j ξ+deriv P.f (x ξ)*p ξ = source P x ξ) :
    Graph 0 (x,-p) ((v,-q)-field hp (x,-p)) := by
  have hu : v-(field hp (x,-p)).1 = l := by
    change v-(feedbackMap hp.geometry (-p)-react P x) = l
    rw [map_neg,← he,← hf.unique (reaction hp hx)]
    abel
  have hw : -(-q-(field hp (x,-p)).2) = -j := by
    apply Lp.ext
    filter_upwards [field_ae (X := (x,-p)) hp hx,Lp.coeFn_neg p,Lp.coeFn_neg j,
      Lp.coeFn_neg q,Lp.coeFn_neg (-q-(field hp (x,-p)).2),
      Lp.coeFn_sub (-q) (field hp (x,-p)).2,ha] with ξ hi h₁ h₂ h₃ h₄ h₅ ha
    change (field hp (x,-p)).2 ξ = deriv P.f (x ξ) * (-p) ξ + source P x ξ at hi
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.neg_apply,Pi.sub_apply,hi]
    linarith only [ha]
  apply graph_zero.mpr
  simp only [Prod.fst_sub,Prod.snd_sub,hu,hw]
  exact ⟨hy,by simpa only [neg_one_smul] using hz.smul (-1)⟩

theorem steady (hp : Model P) (hb : b ∈ wells P) :
    Graph 0 (label P b) (-field hp (label P b)) := by
  have ht := steadyTriple hp hb
  obtain ⟨l,F,hy,hf,he⟩ := (steady_iff_drift hp.geometry).mp ht.1.1
  obtain ⟨j,hz,ha⟩ := ht.2.1
  rw [ht.feedback hp,map_neg,← feedbackMap_apply] at he
  have hw := equation (v := 0) (q := 0) hp (well_bound hp hb) hy hf
    (by rw [he]; abel) hz (by
      filter_upwards [ha,Lp.coeFn_zero ℝ 2 (dx g)] with ξ hh h₀
      simpa only [h₀,Pi.zero_apply,neg_zero,zero_sub] using hh)
  rwa [neg_zero,Prod.mk_zero_zero,zero_sub] at hw

theorem arc_of_primitive (hg : Allowed g) (hc : ContinuousOn X (Icc s t))
    (hf : ContinuousOn f (Icc s t)) {v : ℝ → E g} (hv : Primitive s t X v)
    (he : ∀ᵐ r ∂dt s t, Graph V (X r) (v r-f r)) : Arc V (Icc s t) X f := by
  refine ⟨hc,hf,?_⟩
  intro a b hi ht
  have ha := hi (left_mem_Icc.mpr ht)
  have hb := hi (right_mem_Icc.mpr ht)
  have hi' := dt_mono ha.1 hb.2
  have hu := (dt_integrable_iff ht).mpr (on_integrable hc hi ht)
  have hw := (dt_integrable_iff ht).mpr (on_integrable hf hi ht)
  have hj : Integrable (fun r => v r-f r) (dt a b) := (hv.1.mono_measure hi').sub hw
  have hj' : Integrable (fun r => v r-f r-V (X r)) (dt a b) := hj.sub (V.integrable_comp hu)
  rw [graph_iff hg,hv.sub_eq_integral hb ha,← dt_integral ht,← dt_integral ht,← dt_integral ht,
    ← integral_sub (hv.1.mono_measure hi') hw,← V.integral_comp_comm hu,
    ← integral_sub hj (V.integrable_comp hu),← (G hg).integral_comp_comm hj']
  apply integral_congr_ae
  filter_upwards [ae_mono hi' he] with r hr
  exact (graph_iff hg).mp hr

def phase (y p : Path g) (r : ℝ) : E g := (y r,-p r)

theorem phase_mem (h : System hp T x u y z S) {r : ℝ} (hr : r ∈ Icc 0 T) :
    phase y z r ∈ box g S := ⟨h.stateBound r hr,bounded_neg (h.adjBound r hr)⟩

theorem phase_cont (h : System hp T x u y z S) :
    ContinuousOn (phase y z) (Icc 0 T) := h.state.2.2.1.prodMk h.adj.1.neg

theorem system_arc (h : System hp T x u y z S) (hs : 0 < s) (ht : s < t) (hT : t ≤ T) :
    Arc 0 (Icc s t) (phase y z) (field hp ∘ phase y z) := by
  have hi := Icc_subset_Icc hs.le hT
  obtain ⟨⟨v,l,F,hv,he⟩,q,j,hq,ha⟩ := h.motion hs ht hT
  refine arc_of_primitive (v := fun r => (v r,(-q) r)) hp.geometry ((phase_cont h).mono hi)
    ((field_cont hp S).comp ((phase_cont h).mono hi) (fun _ hr => phase_mem h (hi hr)))
    ⟨hv.primitive.1.prodMk hq.neg.primitive.1,?_⟩ ?_
  · intro r hr
    rw [integral_pair (hv.primitive.1.mono_measure (dt_mono le_rfl hr.2))
      (hq.neg.primitive.1.mono_measure (dt_mono le_rfl hr.2))]
    exact Prod.ext (hv.2.2.1 r hr) (hq.neg.2.2.1 r hr)
  filter_upwards [dt_ae_closed s t,hv.2.2.2,hq.2.2.2,he,ha] with r hr hy hz h₁ h₂
  exact equation hp (h.stateBound r (hi hr)) hy h₁.1 h₁.2 hz h₂

end Hamilton

end HeatRigidity
