module

public import RigidityProof.Increments

/-!
## Lower semicontinuity on any fixed finite interval

Weakly converging controls give converging state costs on a subsequence by the
inherited heat compactness theorem. The effort term uses its exact support plane.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T s : ℝ} {D : Set ℝ} {x : H g} {X : ℕ → H g}
  {b : L2time 0 T (U g)} {B : ℕ → L2time 0 T (U g)}

theorem weak_tracking_subsequence (hp : Model P) (hT : 0 ≤ T)
    (hx : Tendsto X atTop (𝓝 x)) (hw : WeakLimit B b) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun n => finiteExcess P T (X (τ n)) (⇑(B (τ n))) - ‖B (τ n)‖^2/2)
        atTop (𝓝 (finiteExcess P T x (⇑b) - ‖b‖^2/2)) := by
  let Y := fun n => flow P T (X n) (⇑(B n))
  have hY (n : ℕ) : Heat P T (X n) (⇑(B n)) (Y n) := flow_heat hp hT _ (Lp.memLp _)
  obtain ⟨z,hz,τ,hτ,hl⟩ := Heat.weak_subseq (Y := Y) hp hY hx (fun _ => EventuallyEq.rfl) hw
  have he {a : H g} {u : L2time 0 T (U g)} {y : Path g} (hy : Heat P T a (⇑u) y) :
      finiteExcess P T a (⇑u) - ‖u‖^2/2 =
        P.β/2 * ‖(track_mem hp hy.2.2.1).toLp _‖^2 - m P*T := by
    rw [finiteExcess_eq hp hy,hy.cost_norm hp,Lp.toLp_coeFn]
    ring
  refine ⟨τ,hτ,?_⟩
  have ht := uniform_time_limit (fun n => track_mem hp (hY (τ n)).2.2.1)
    (track_mem hp hz.2.2.1) (track_limit hp hl)
  rw [he hz]
  exact (((ht.norm.pow 2).const_mul (P.β/2)).sub_const (m P*T)).congr
    (fun n => (he (hY (τ n))).symm)

theorem finite_weak_lower (hp : Model P) (hT : 0 ≤ T)
    (hx : Tendsto X atTop (𝓝 x)) (hw : WeakLimit B b) {r : ℝ}
    (hr : r < finiteExcess P T x (⇑b)) :
    ∀ᶠ n in atTop, r < finiteExcess P T (X n) (⇑(B n)) := by
  by_contra hn
  obtain ⟨σ,hs,hσ⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨τ,ht,hc⟩ := weak_tracking_subsequence hp hT (hx.comp hs.tendsto_atTop)
    (hw.subseq hs)
  have he := hc.add ((hw.subseq (hs.comp ht) b).sub_const (‖b‖^2/2))
  rw [real_inner_self_eq_norm_sq,show finiteExcess P T x (⇑b) - ‖b‖^2/2 +
    (‖b‖^2 - ‖b‖^2/2) = finiteExcess P T x (⇑b) by ring] at he
  obtain ⟨i,hi⟩ := (he.eventually_const_lt hr).exists
  have h := sq_nonneg ‖B (σ (τ i))-b‖
  rw [norm_sub_sq_real] at h
  apply hσ (τ i)
  simp only [Function.comp_apply] at hi
  linarith only [hi,h]

theorem finite_strong_upper (hp : Model P) (hT : 0 ≤ T)
    (hx : Tendsto X atTop (𝓝 x)) (hw : Tendsto B atTop (𝓝 b)) {r : ℝ}
    (hr : finiteExcess P T x (⇑b) < r) :
    ∀ᶠ n in atTop, finiteExcess P T (X n) (⇑(B n)) < r := by
  by_contra hn
  obtain ⟨σ,hs,hσ⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨τ,ht,hc⟩ := weak_tracking_subsequence hp hT (hx.comp hs.tendsto_atTop)
    ((weak_of_strong hw).subseq hs)
  have he := hc.add (((hw.comp (hs.comp ht).tendsto_atTop).norm.pow 2).div_const 2)
  rw [sub_add_cancel] at he
  obtain ⟨i,hi⟩ := (he.eventually_lt_const hr).exists
  apply hσ (τ i)
  simpa only [Function.comp_apply,sub_add_cancel] using hi

theorem finite_regular {A : Type} [MetricSpace A] {init : A → H g} {base : A → U g}
    (hp : Model P) (hT : 0 ≤ T) (h : Icc s (s+T) ⊆ D)
    (hi : Continuous init) (hb : Continuous base) (K : Set (Incr g D)) :
    RegularCost K (fun x v => finiteExcess P T (init x) (⇑(localInput h (base x) v))) := by
  have hc : Continuous (fun x => Lp.constL 2 (dt 0 T) ℝ (base x)) :=
    (Lp.constL _ _ _).continuous.comp hb
  constructor
  · intro x
    refine ⟨-m P*T,?_⟩
    rintro _ ⟨v,_,rfl⟩
    dsimp only [finiteExcess]
    rw [neg_mul]
    exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (hp.cost_nonneg _ _ _))
  · intro x w _ z v hz _ hv r hr
    have hL := (weak_of_strong (hc.continuousAt.tendsto.comp hz)).add (hv.map (timePull h))
    exact finite_weak_lower hp hT (hi.continuousAt.tendsto.comp hz) hL hr
  intro x w _ z hz r hr
  have hL := (hc.continuousAt.tendsto.comp hz).add_const (timePull h w)
  exact finite_strong_upper hp hT (hi.continuousAt.tendsto.comp hz) hL hr

end HeatRigidity
