module

public import RigidityProof.PhaseSubseq

/-!
## Passing the signed equation to the closed half line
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

theorem endpoints (hg : Allowed g) {V : Mat g} {F : ℝ → E g}
    (hc : ContinuousOn X (Icc s t)) (hf : ContinuousOn F (Icc s t))
    (ha : ∀ a b, s < a → a < b → b < t → Arc V (Icc a b) X F) :
    Arc V (Icc s t) X F := by
  refine ⟨hc,hf,?_⟩
  intro a b hi ht
  rcases ht.eq_or_lt with rfl|hl
  · simp only [intervalIntegral.integral_same,sub_self,Graph,map_zero,Prod.fst_zero,
      Prod.snd_zero]
    exact ⟨Dirichlet.zero _,Dirichlet.zero _⟩
  obtain ⟨u,v,h,hu,hv⟩ := inner_cuts hl
  have hu' (n) : u n ∈ Icc a b := ⟨(h n).1.le,((h n).2.1.trans (h n).2.2).le⟩
  have hv' (n) : v n ∈ Icc a b := ⟨((h n).1.trans (h n).2.1).le,(h n).2.2.le⟩
  have hh (n) : a ≤ u n ∧ u n ≤ v n ∧ v n ≤ b :=
    ⟨(hu' n).1,(h n).2.1.le,(hv' n).2⟩
  have hj := hc.mono hi
  refine Graph.limit hg ?_ (int_between hj.integrableOn_Icc ht hh hu hv)
    (((end_right hj ht hv' hv).sub (end_left hj ht hu' hu)).sub
      (int_between (hf.mono hi).integrableOn_Icc ht hh hu hv))
  exact Eventually.of_forall fun n =>
    (ha _ _ ((hi (left_mem_Icc.mpr ht)).1.trans_lt (h n).1) (h n).2.1
      ((h n).2.2.trans_le (hi (right_mem_Icc.mpr ht)).2)).eq (Subset.rfl) (h n).2.1.le

theorem closed_system {y p : Path g} {u : Input g} (h : System hp T x u y p S) :
    Arc 0 (Icc 0 T) (phase y p) (field hp ∘ phase y p) :=
  endpoints hp.geometry (phase_cont h)
    ((field_cont hp S).comp (phase_cont h) (fun _ hr => phase_mem h hr))
    (fun _ _ ha hb hc => system_arc h ha hb hc.le)

theorem half_arc {V : Mat g} {F : ℝ → E g}
    (ha : ∀ T : ℝ, 0 ≤ T → Arc V (Icc 0 T) X F) : Arc V (Ici 0) X F := by
  have hc {G : ℝ → E g} (h : ∀ T : ℝ, 0 ≤ T → ContinuousOn G (Icc 0 T)) :
      ContinuousOn G (Ici 0) := by
    intro r hr
    exact (h (r+1) (hr.trans (lt_add_one _).le) r ⟨hr,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one _))))
  refine ⟨hc (fun T ht => (ha T ht).cont),hc (fun T ht => (ha T ht).force),?_⟩
  intro s t hi ht
  have hs := hi (left_mem_Icc.mpr ht)
  exact (ha t (hs.trans ht)).eq (Icc_subset_Icc hs le_rfl) ht

theorem arc_field_limit (hp : Model P) {J : Set ℝ} {B : ℕ → ℝ → E g}
    (hl : TendstoUniformlyOn B X atTop J)
    (he : ∀ᶠ i in atTop, Arc 0 J (B i) (field hp ∘ B i) ∧ ∀ t ∈ J, B i t ∈ box g S) :
    Arc 0 J X (field hp ∘ X) ∧ ∀ t ∈ J, X t ∈ box g S := by
  have hx (t) (ht : t ∈ J) := (box_closed g S).mem_of_tendsto (hl.tendsto_at ht)
    (he.mono fun i h => h.2 t ht)
  refine ⟨Arc.limit (W := fun i => field hp ∘ B i) hp.geometry (he.mono fun i h => h.1) hl ?_,hx⟩
  obtain ⟨K,hK,hk⟩ := field_lip hp S
  rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
  intro ε hε
  filter_upwards [hl (ε/K) (by positivity),he] with i hi he t ht
  rw [Function.comp_apply,Function.comp_apply,dist_eq_norm]
  have hv := hi t ht
  rw [dist_eq_norm,lt_div_iff₀' hK] at hv
  exact (hk _ (hx t ht) _ (he.2 _ ht)).trans_lt hv

end Hamilton

end HeatRigidity
