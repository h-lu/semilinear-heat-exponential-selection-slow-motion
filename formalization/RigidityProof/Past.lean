module

public import RigidityProof.Envelopes

/-!
## Construction of the bounded solution on the past half-line

Start at b at time −n. On every closed subinterval the dependence on the
artificial left endpoint tends to zero, with the same control throughout.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {a : U g} {b : H g} {u : Input g} {y z : Path g} {C σ s t : ℝ}

theorem past_piece_bound (hp : Model P) (hb : Steady P b a)
    (hC : 0 ≤ C) (hσ : 0 < σ) (hu : Fits (Iic 0) a C σ u)
    (hy : Segment P u y s t) (hx : y s = b) (ht : t ≤ 0) :
    ‖y t - b‖ ≤ C / gap g * taper σ t := by
  have he : ∀ᵐ r ∂dt s t, ‖u r - a‖ ≤ C * taper σ t := by
    filter_upwards [hu.on_segment (s := s) (t := t) (fun _ h => h.2.trans ht),
      dt_ae_closed s t] with r hr h
    apply hr.trans
    rw [taper_left σ (h.2.trans ht),taper_left σ ht]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hσ.le)) hC
  have h := hy.bound hp hb (mul_nonneg hC (taper_pos _ _).le) he
  simpa only [hx,sub_self,norm_zero,mul_zero,zero_add,div_mul_eq_mul_div] using h

theorem past_solution (hp : Model P) (hb : Steady P b a) (hC : 0 ≤ C) (hσ : 0 < σ)
    (hu : Fits (Iic 0) a C σ u) :
    ∃ y, past P u y ∧ ∀ t ≤ 0, ‖y t - b‖ ≤ C / gap g * taper σ t := by
  choose Y hY h0 using fun n : ℕ => Segment.exists hp (neg_nonpos.mpr (Nat.cast_nonneg n))
    b (hu.local_mem (fun _ h => h.2))
  have hg := gap_pos hp.geometry
  have hbound (n : ℕ) (t : ℝ) (hn : -(n:ℝ) ≤ t) (ht : t ≤ 0) :
      ‖Y n t - b‖ ≤ C / gap g * taper σ t :=
    past_piece_bound hp hb hC hσ hu ((hY n).part hp.geometry le_rfl hn ht) (h0 n) ht
  have hconv (t : ℝ) (ht : t ≤ 0) : ∃ x, Tendsto (fun n => Y n t) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hl := ((taper_tendsto hσ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C / gap g)
    rw [mul_zero] at hl
    obtain ⟨N,hN,hεN⟩ := (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (-t))).and (hl.eventually_lt_const hε)).exists
    have hNt : -(N:ℝ) ≤ t := neg_le.mp hN
    refine ⟨N,fun n hn => ?_⟩
    have h' : -(n:ℝ) ≤ -(N:ℝ) := neg_le_neg (by exact_mod_cast hn)
    have he := ((hY n).part hp.geometry h' hNt ht).nonexpansive
      ((hY N).part hp.geometry le_rfl hNt ht) hp
    rw [h0,dist_eq_norm (Y n (-(N:ℝ)))] at he
    apply (he.trans (hbound n _ h' (neg_nonpos.mpr (Nat.cast_nonneg _)))).trans_lt
    simpa only [Function.comp_apply,taper,abs_neg] using hεN
  choose! y hy using hconv
  have hyb (t : ℝ) (ht : t ≤ 0) : ‖y t - b‖ ≤ C / gap g * taper σ t := by
    apply le_of_tendsto ((hy t ht).sub_const b).norm
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (-t))] with n hn using hbound n t (neg_le.mp hn) ht
  refine ⟨y,⟨⟨C / gap g + ‖b‖,fun t ht => ?_⟩,?_⟩,hyb⟩
  · exact (norm_le_norm_sub_add (y t) b).trans (add_le_add
      ((hyb t ht).trans (mul_le_of_le_one_right (by positivity) (taper_le_one hσ.le t))) le_rfl)
  intro L hL
  have hl := neg_nonpos.mpr hL
  obtain ⟨z,hz,hz0⟩ := Segment.exists hp hl (y (-L)) (hu.local_mem (fun _ h => h.2))
  have he : EqOn z y (Icc (-L) 0) := by
    intro t ht
    apply dist_le_zero.mp
    have h := (tendsto_const_nhds (x := z t)).dist (hy t ht.2)
    have h' := (tendsto_const_nhds (x := z (-L))).dist (hy (-L) hl)
    rw [hz0,dist_self] at h'
    apply le_of_tendsto_of_tendsto h h'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop L)] with n hn
    rw [← hz0]
    exact (hz.part hp.geometry le_rfl ht.1 ht.2).nonexpansive
      ((hY n).part hp.geometry (neg_le_neg hn) ht.1 ht.2) hp
  rw [Segment,zero_sub,neg_neg,hz0] at hz
  exact hz.congr hp.geometry EventuallyEq.rfl
    (fun t ht => he (show -L + t ∈ Icc (-L) 0 from
      ⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2]⟩))

theorem past_unique (hp : Model P) (hy : past P u y) (hz : past P u z) : EqOn y z (Iic 0) := by
  obtain ⟨B,hB⟩ := hy.1
  obtain ⟨D,hD⟩ := hz.1
  intro t ht
  have hg := gap_pos hp.geometry
  have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hg)).mul_const (B+D)
  rw [zero_mul] at hl
  apply dist_le_zero.mp
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  have hs := sub_le_self t hL
  have he := (past_segment hp hy hs ht).contract (past_segment hp hz hs ht) hp EventuallyEq.rfl
  rw [sub_sub_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((dist_le_norm_add_norm _ _).trans
    (add_le_add (hB _ (hs.trans ht)) (hD _ (hs.trans ht)))) (Real.exp_pos _).le)

end HeatRigidity
