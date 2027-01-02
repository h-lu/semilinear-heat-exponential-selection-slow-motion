module

public import RigidityProof.ReplayLag

/-!
## Long optimal continuations of a bounded prefix with an arbitrary defect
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

theorem cost_gap_limit (hw : ValueLimit P W) (h : Heat P L x u y) :
    Tendsto (fun t => cost P L u y + value P t (y L) - value P (L+t) x) atTop
      (𝓝 (HeatSelection.defect P W u y 0 L)) := by
  have ht : Tendsto (fun t : ℝ => L+t) atTop atTop :=
    tendsto_atTop_add_const_left _ L tendsto_id
  rw [defect_full,h.2.2.2.1]
  refine (((hw.point (y L)).const_add (excess P L u y)).sub ((hw.point x).comp ht)).congr ?_
  intro t
  simp only [Function.comp_apply,HeatSelection.reduced,excess]
  ring

theorem extend_state (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ B K : ℝ, 0 ≤ B ∧ 1 ≤ K ∧ ∀ {L T a η : ℝ} {b x : H g} {u : Input g} {y : Path g},
      BoundedArc P S L x u y → b ∈ wells P → L ≤ T → 0 < a → 0 < η →
      (∀ t ∈ Icc 0 L, ‖y t-b‖ ≤ a) →
      ∃ D v z, T ≤ D ∧ BoundedArc P B D x v z ∧
        EqOn z y (Icc 0 L) ∧ v =ᵐ[dt 0 L] u ∧
        (∀ t ∈ Icc 0 T, ‖z t-b‖ ≤ K*a) ∧
        cost P D v z - value P D x ≤ HeatSelection.defect P W u y 0 L + η := by
  obtain ⟨A,_,hA,he⟩ := ray_exists hp hw hS
  obtain ⟨M,_,hc⟩ := hp.optimal_input_bound (S*‖ones g‖)
  obtain ⟨K,hK,hk⟩ := relative_state hp hw hm h hA
  let B := max S (max A M)
  have hsb : S ≤ B := le_max_left ..
  have hab : A ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hmb : M ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hK' := zero_le_one.trans hK
  refine ⟨B,K+1,hS.trans hsb,le_add_of_nonneg_left hK',?_⟩
  intro L T a η b x u y hy hb ht ha hη hi
  obtain ⟨X,hx,_,D,U,Y,Z,⟨hd,ho⟩,hs,hl⟩ := he (y L) hy.last
  have h₁ := hk hx hb
  have h₂ := (cost_gap_limit hw hy.heat).comp hd
  have hT := hy.heat.1.trans ht
  have h₃ := Metric.tendstoUniformlyOn_iff.mp (hl hT Icc_subset_Ici_self) a ha
  obtain ⟨i,hD,hg,hr⟩ := ((hd.eventually (eventually_ge_atTop T)).and
    ((h₂.eventually_le_const (lt_add_of_pos_right _ hη)).and h₃)).exists
  have h₄ := (ho i).2
  have hj : BoundedArc P B (D i) (y L) (U i) (Y i) :=
    ⟨h₄.1,fun _ hh => ((hs i).stateBound _ hh).mono hab,
      (hc hy.last.norm_le h₄).mono fun _ h' => h'.trans hmb⟩
  refine ⟨L+D i,_,_,hD.trans (le_add_of_nonneg_left hy.heat.1),
    (hy.mono hsb).join hp hj,join_left,join_left_ae,?_,?_⟩
  · intro t ht'
    unfold joinAt
    split_ifs with hh
    · exact (hi _ ⟨ht'.1,hh⟩).trans (le_mul_of_one_le_left ha.le (le_add_of_nonneg_left hK'))
    have hh' := sub_nonneg.mpr (le_of_not_ge hh)
    have hr' := hr (t-L) ⟨hh',(sub_le_self t hy.heat.1).trans ht'.2⟩
    rw [dist_comm,dist_eq_norm] at hr'
    have hu : ‖Y i (t-L)-(X (t-L)).1‖ ≤ a := (max_le_iff.mp hr'.le).1
    have hv := (h₁ _ hh').trans (mul_le_mul_of_nonneg_left
      (hi L (right_mem_Icc.mpr hy.heat.1)) hK')
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X (t-L)).1 _).trans
      ((add_le_add hu hv).trans_eq (by ring))
  rw [hy.heat.join_cost h₄.1 hp,h₄.cost_eq]
  exact hg

end Coercive

end HeatRigidity
