module

public import RigidityProof.BlockSum

/-!
## A longer block contracting from every bounded starting state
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

variable {κ : ℝ}

theorem small_sum (hp : Model P) (hw : ValueLimit P W)
    (hκ : 0 < κ) (hC : 0 < C) (hL : 0 ≤ L) (hε : 0 < ε) (he : block P W S L ε κ C)
    {n : ℕ} (hn : 1 ≤ n) (hy : BoundedArc P S (n*L) x u y) (hx : Metric.infDist x (wells P) ≤ ε)
    (hd : C*HeatSelection.defect P W u y 0 (n*L) ≤ ε^2/2) :
    contraction P W κ C (n*L) x u y := by
  refine sum_blocks hp hw hκ hC hL hn hy ?_
  intro b v z hz hb
  apply he hz
  rcases hb with rfl|hb
  · exact hx
  exact le_of_sq_le_sq (hb.trans (by
    linarith only [pow_le_pow_left₀ Metric.infDist_nonneg hx 2,hd])) hε.le

theorem last_small (hp : Model P) (hw : ValueLimit P W)
    (ht : L ≤ T) (hl : 0 ≤ L)
    (he : ∀ {x : H g} {u : Input g} {y : Path g},
      BoundedArc P S L x u y → HeatSelection.defect P W u y 0 L ≤ δ →
      Metric.infDist (y L) (wells P) ≤ ε)
    (hy : BoundedArc P S T x u y) (hd : HeatSelection.defect P W u y 0 T ≤ δ) :
    Metric.infDist (y T) (wells P) ≤ ε := by
  have hs := sub_nonneg.mpr ht
  have hr : T-L ≤ T := sub_le_self _ hl
  have hi := hy.part hp hs hr le_rfl
  have hj := (hy.heat.defect_le hp hw hs hr le_rfl le_rfl).trans hd
  rw [defect_part] at hj
  rw [sub_sub_cancel] at hi hj
  simpa only [offset,sub_add_cancel] using he hi hj

theorem global_block (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : prefixPower P W) (hS : 0 ≤ S) :
    ∃ T κ C : ℝ, 0 < T ∧ 0 < κ ∧ 0 < C ∧
      ∀ {x : H g} {u : Input g} {y : Path g}, BoundedArc P S T x u y →
        contraction P W κ C T x u y := by
  obtain ⟨L,ε,κ,A,hL,hε,hκ,hκ',hA,hb⟩ := local_block hp hw hm (ray_power hp hw h) hS
  obtain ⟨ℓ,δ,hℓ,hδ,he⟩ := far_endpoint hp hw h hS (half_pos hε)
  obtain ⟨n,hn⟩ := exists_nat_ge ℓ
  have hn₁ : 1 ≤ n := by exact_mod_cast hℓ.trans hn
  let T := (n:ℝ)*L
  have ht : ℓ ≤ T := hn.trans (le_mul_of_one_le_right (Nat.cast_nonneg n) hL)
  have hT := zero_lt_one.trans_le (hℓ.trans ht)
  obtain ⟨M,hM,hc⟩ := arc_charges hp S T
  let k := min κ (ε^2/(4*M))
  let d := min δ (ε^2/2/A)
  let C := max A (M/d)
  have hk : 0 < k := by unfold k; positivity
  have hd : 0 < d := by unfold d; positivity
  have hk' : k ≤ κ := min_le_left ..
  have hc' : A ≤ C := le_max_left ..
  have hC := hA.trans_le hc'
  refine ⟨T,k,C,hT,hk,hC,?_⟩
  intro x u y hy
  have hd' := hy.heat.defect_nonneg hp hw le_rfl hT.le le_rfl
  have h₁ := dissipation_nonneg P y u 0 T
  have h₂ := hc hy
  rcases le_total d (HeatSelection.defect P W u y 0 T) with hg|hg
  · have hi : M ≤ C*d := (div_le_iff₀ hd).mp (le_max_right ..)
    exact (add_le_add le_rfl (mul_le_of_le_one_left h₁ (hk'.trans hκ'))).trans
      (h₂.trans ((hi.trans (mul_le_mul_of_nonneg_left hg hC.le)).trans
        (le_add_of_nonneg_left (by positivity))))
  rcases le_total (Metric.infDist x (wells P)) ε with hx|hx
  · have hh := small_sum hp hw hκ hA (zero_le_one.trans hL) hε hb hn₁ hy hx
      ((le_div_iff₀' hA).mp (hg.trans (min_le_right ..)))
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' h₁)).trans
      (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' hd')))
  have hi := last_small hp hw ht (zero_le_one.trans hℓ) he hy (hg.trans (min_le_left ..))
  have hj := (le_div_iff₀ (by positivity : 0 < 4*M)).mp (show k ≤ ε^2/(4*M) from min_le_right ..)
  have hm' := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h₂) hk.le
  unfold contraction
  linarith only [pow_le_pow_left₀ Metric.infDist_nonneg hi 2,pow_le_pow_left₀ hε.le hx 2,
    hj,hm',mul_nonneg hC.le hd']

end Coercive

end HeatRigidity
