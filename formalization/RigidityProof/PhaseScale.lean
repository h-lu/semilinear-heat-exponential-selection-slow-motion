module

public import RigidityProof.PhaseLabel

/-!
## Blow-ups of the integrated Hamiltonian equation, including nonzero limiting scales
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

variable {R S a δ : ℝ} {b : H g} {hp : Model P} {X Z : E g} {I : Set ℝ}

def lift (P : Problem g) (b : H g) (a : ℝ) (Z : E g) : E g :=
  label P b + a • Z

def scale (P : Problem g) (b : H g) (a : ℝ) (X : E g) : E g :=
  a⁻¹ • (X-label P b)

def force (hp : Model P) (b : H g) (a : ℝ) (Z : E g) : E g :=
  if a = 0 then V hp b Z
  else a⁻¹ • (field hp (lift P b a Z) - field hp (label P b))

theorem lift_scale (ha : 0 < a) :
    lift P b a (scale P b a X) = X := by
  rw [lift,scale,smul_inv_smul₀ ha.ne',add_sub_cancel]

theorem force_scale (hp : Model P) (ha : 0 < a) :
    force hp b a (scale P b a X) = a⁻¹ • (field hp X-field hp (label P b)) := by
  rw [force,ite_eq_right ha.ne',lift_scale ha]

theorem force_estimate (hp : Model P) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {b : H g} {a : ℝ} {Z : E g}, 0 < a → label P b ∈ box g R →
      lift P b a Z ∈ box g R → ‖force hp b a Z‖ ≤ K * ‖Z‖ := by
  obtain ⟨K,hK,h⟩ := field_lip hp R
  refine ⟨K,hK,?_⟩
  intro b a Z ha hb hz
  rw [force,ite_eq_right ha.ne',norm_smul]
  refine (mul_le_mul_of_nonneg_left (h _ hz _ hb) (norm_nonneg _)).trans_eq ?_
  rw [lift,add_sub_cancel_left,norm_smul,norm_inv,mul_left_comm,← mul_assoc ‖a‖⁻¹,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha.ne'),one_mul]

theorem force_linear (hp : Model P) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {b : H g} {a δ : ℝ} {Z : E g}, 0 < a → 0 ≤ δ → b ∈ wells P →
      label P b ∈ box g R → lift P b a Z ∈ box g R → PairBound Z δ →
      ‖force hp b a Z-V hp b Z‖ ≤ K * a * δ^2 := by
  obtain ⟨K,hK,h⟩ := field_error hp R hR
  refine ⟨K,hK,?_⟩
  intro b a δ Z ha hδ hb hb' hx hz
  have hd : PairBound (lift P b a Z-label P b) (‖a‖*δ) := by
    rw [lift,add_sub_cancel_left]
    exact hz.smul _
  have he := h (jet hp b hb) hb' hx hd (by positivity)
  rw [← V_eq hp hb] at he
  have hh : force hp b a Z-V hp b Z =
      a⁻¹ • (field hp (lift P b a Z)-field hp (label P b)-V hp b (lift P b a Z-label P b)) := by
    rw [force,ite_eq_right ha.ne',lift,add_sub_cancel_left,map_smul,smul_sub _ _ (a • _),inv_smul_smul₀ ha.ne']
  rw [hh,norm_smul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_
  rw [norm_inv,Real.norm_eq_abs,abs_of_pos ha]
  field_simp

theorem arc_scale (hp : Model P) (hb : b ∈ wells P) (ha : 0 < a)
    {X : ℝ → E g} (h : Arc 0 I X (field hp ∘ X)) :
    Arc 0 I (scale P b a ∘ X) (force hp b a ∘ (scale P b a ∘ X)) := by
  refine ((h.sub (Arc.stationary (steady hp hb))).smul a⁻¹).congr (fun _ _ => rfl) ?_
  intro r _
  exact force_scale hp ha

theorem graph_scale (hp : Model P) (hb : b ∈ wells P) (ha : 0 < a)
    (h : Graph 0 X (-field hp X)) :
    Graph 0 (scale P b a X) (-force hp b a (scale P b a X)) := by
  rw [force_scale hp ha,← smul_neg,neg_sub',scale]
  exact ((h.sub (steady hp hb))).smul _

theorem box_closed (g : Geometry) (R : ℝ) : IsClosed (box g R) := by
  apply IsSeqClosed.isClosed
  intro X x hx ht
  exact ⟨BoundedBy.of_tendsto ht.fst_nhds (fun n => (hx n).1),
    BoundedBy.of_tendsto ht.snd_nhds (fun n => (hx n).2)⟩

section
variable {ι : Type} {l : Filter ι} {B : ι → H g} {A : ι → ℝ} {U : ι → E g}

theorem label_limit (hp : Model P) (hb : b ∈ wells P) (hl : Tendsto B l (𝓝 b))
    (hi : ∀ᶠ n in l, B n ∈ wells P) : Tendsto (fun i => label P (B i)) l (𝓝 (label P b)) :=
  (label_cont hp b hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,hi⟩)

theorem lift_limit (hp : Model P) (hb : b ∈ wells P) (hl : Tendsto B l (𝓝 b))
    (hi : ∀ᶠ n in l, B n ∈ wells P) (ha : Tendsto A l (𝓝 a))
    (hu : Tendsto U l (𝓝 Z)) :
    Tendsto (fun i => lift P (B i) (A i) (U i)) l (𝓝 (lift P b a Z)) :=
  (label_limit hp hb hl hi).add (ha.smul hu)

theorem limit_close {F : Type} [NormedAddCommGroup F] {u v : ι → F} {z : F}
    (hv : Tendsto v l (𝓝 z)) (he : Tendsto (fun i => ‖u i-v i‖) l (𝓝 0)) :
    Tendsto u l (𝓝 z) := by
  have ht : Tendsto (fun i => u i-v i) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr he
  simpa only [sub_add_cancel,zero_add] using ht.add hv

theorem force_limit [l.NeBot] (hp : Model P) (hb : b ∈ wells P) (hl : Tendsto B l (𝓝 b))
    (hi : ∀ᶠ n in l, B n ∈ wells P) (ha : Tendsto A l (𝓝 a))
    (hu : Tendsto U l (𝓝 Z)) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (h : ∀ᶠ i in l, 0 < A i ∧ label P (B i) ∈ box g R ∧
      lift P (B i) (A i) (U i) ∈ box g R ∧ PairBound (U i) δ) :
    Tendsto (fun i => force hp (B i) (A i) (U i)) l (𝓝 (force hp b a Z)) := by
  by_cases hz : a = 0
  · subst a
    have hv : Tendsto (fun i => V hp (B i)) l (𝓝 (V hp b)) :=
      (V_cont hp b hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,hi⟩)
    have hc : Continuous (fun p : Mat g × E g => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    have hv' : Tendsto (fun i => V hp (B i) (U i)) l (𝓝 (force hp b 0 Z)) := by
      rw [force,ite_eq_left rfl]
      exact hc.continuousAt.tendsto.comp (hv.prodMk_nhds hu)
    obtain ⟨K,hK,hk⟩ := force_linear hp R hR
    apply limit_close hv'
    have he := (tendsto_const_nhds (x := K) |>.mul ha).mul (tendsto_const_nhds (x := δ^2))
    rw [mul_zero,zero_mul] at he
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [hi,h] with i hi hh
    exact hk hh.1 hδ hi hh.2.1 hh.2.2.1 hh.2.2.2
  have hu' := lift_limit hp hb hl hi ha hu
  have hl' := label_limit hp hb hl hi
  have h₁ := h.mono fun _ hi => hi.2.2.1
  have h₂ := h.mono fun _ hi => hi.2.1
  have he := (field_cont hp R _ ((box_closed g R).mem_of_tendsto hu' h₁)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu',h₁⟩)
  have hf := (field_cont hp R _ ((box_closed g R).mem_of_tendsto hl' h₂)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl',h₂⟩)
  rw [force,ite_eq_right hz]
  exact ((ha.inv₀ hz).smul (he.sub hf)).congr' (h.mono fun i hi => by
    simp only [Function.comp_apply,force,ite_eq_right hi.1.ne'])

end
end Hamilton

end HeatRigidity
