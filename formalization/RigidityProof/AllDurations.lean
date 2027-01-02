module

public import RigidityProof.GlobalBlock

/-!
## Zero-defect completion to a grid and the duration-independent cost bound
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

theorem complete_duration (hp : Model P) (hw : ValueLimit P W) (hS : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T L : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedArc P S T x u y → T ≤ L →
      ∃ v z, BoundedArc P B L x v z ∧ dissipation P y u 0 T ≤ dissipation P z v 0 L ∧
        HeatSelection.defect P W u y 0 T = HeatSelection.defect P W v z 0 L := by
  obtain ⟨A,_,hA,he⟩ := ray_exists hp hw hS
  obtain ⟨M,_,hm⟩ := hw.input_bound hp (mul_nonneg hA (norm_nonneg (ones g)))
  let B := max S (max A M)
  have hs : S ≤ B := le_max_left ..
  have ha : A ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hm' : M ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,hS.trans hs,?_⟩
  intro T L x u y hy hl
  obtain ⟨X,hx,_⟩ := he (y T) hy.last
  obtain ⟨v,z,hz,h₁⟩ := hx.prefix_cal (L-T) (sub_nonneg.mpr hl)
  have h₂ (t) (ht : t ∈ Icc 0 (L-T)) : BoundedBy (z t) A := by
    rw [h₁ ht]; exact (hx.bounded _ ht.1).1
  have hv : BoundedArc P B (L-T) (y T) v z :=
    ⟨hz.state,fun _ ht => (h₂ _ ht).mono ha,
      (hm (fun _ ht => (h₂ _ ht).norm_le) hz).mono fun _ ht => ht.trans hm'⟩
  have hj := (hy.mono hs).join hp hv
  have hd := dissipation_join hp hy.heat hz.state
  have hh := hy.heat.join_end hz.state
  have hc := hy.heat.join_excess hz.state hp
  rw [add_sub_cancel] at hj hd hh hc
  refine ⟨_,_,hj,hd.symm ▸ le_add_of_nonneg_right (dissipation_nonneg ..),?_⟩
  rw [defect_full,defect_full,hc,hh,hj.heat.2.2.2.1,hy.heat.2.2.2.1]
  linarith only [hz.equality]

theorem all_durations (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : prefixPower P W) (hS : 0 ≤ S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedArc P S T x u y → dissipation P y u 0 T ≤
        K*(Metric.infDist x (wells P)^2 + HeatSelection.defect P W u y 0 T) := by
  obtain ⟨B,hB,he⟩ := complete_duration hp hw hS
  obtain ⟨L,κ,C,hL,hκ,hC,hc⟩ := global_block hp hw hm h hB
  refine ⟨(1+C)/κ,by positivity,?_⟩
  intro T x u y hy
  obtain ⟨n,hn⟩ := exists_nat_gt (T/L)
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl; simp only [Nat.cast_zero] at hn
    exact hn.not_ge (div_nonneg hy.heat.1 hL.le))
  obtain ⟨v,z,hz,hd,hh⟩ := he hy ((div_lt_iff₀ hL).mp hn).le
  have hi := sum_blocks hp hw hκ hC hL.le hn' hz (fun h' _ => hc h')
  refine hd.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀' hκ,hh]
  have hg := hz.heat.defect_nonneg hp hw le_rfl hz.heat.1 le_rfl
  unfold contraction at hi
  linarith only [hi,hg,sq_nonneg (Metric.infDist (z (n*L)) (wells P)),
    sq_nonneg (Metric.infDist x (wells P)),mul_nonneg hC.le (sq_nonneg (Metric.infDist x (wells P)))]

end Coercive

end HeatRigidity
