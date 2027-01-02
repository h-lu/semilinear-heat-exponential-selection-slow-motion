module

public import RigidityProof.ArcCapture

/-!
## The contracting block inequality of Section 7.2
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

theorem collect_block {F : ℝ} (hA : 0 ≤ A) (hF : 0 < F) (hτ : 0 < τ) (K : ℝ) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧
    ∀ {r s a D d : ℝ}, 0 ≤ s → s ≤ a → 0 ≤ d → D ≤ A*a^2+F*d →
      (0 < a → d ≤ τ*a^2 → a ≤ K*r ∧ s ≤ r/2) →
      s^2 + κ*D ≤ r^2/2 + C*d := by
  let κ := 1/(4*(1+A*K^2))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ ≤ 1 := by
    unfold κ
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hA (sq_nonneg K)]
  have hi : κ*A*K^2 ≤ 1/4 := by
    have he : κ*(4*(1+A*K^2)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hk]
  let B := (1+κ*A)/τ
  have hB : 0 < B := by unfold B; positivity
  refine ⟨κ,B+κ*F,hk,hk',by positivity,?_⟩
  intro r s a D d hs ha hd hD he
  have hh := mul_le_mul_of_nonneg_left hD hk.le
  rcases le_or_gt (τ*a^2) d with hl|hl
  · have hu := mul_le_mul_of_nonneg_left hl hB.le
    rw [← mul_assoc,show B*τ = 1+κ*A from div_mul_cancel₀ _ hτ.ne'] at hu
    linarith only [hu,hh,pow_le_pow_left₀ hs ha 2,sq_nonneg r]
  have ha' : 0 < a := (hs.trans ha).lt_of_ne (by
    rintro h;rw [← h] at hl; nlinarith)
  obtain ⟨ht,hu⟩ := he ha' hl.le
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le ht 2)
    (mul_nonneg hk.le hA)
  linarith only [hh,hv,mul_le_mul_of_nonneg_right hi (sq_nonneg r),
    pow_le_pow_left₀ hs hu 2,mul_nonneg hB.le hd]

def block (P : Problem g) (W : H g → ℝ) (S L ε κ C : ℝ) :=
  ∀ {x : H g} {u : Input g} {y : Path g}, BoundedArc P S L x u y →
    Metric.infDist x (wells P) ≤ ε →
    Metric.infDist (y L) (wells P)^2 + κ*dissipation P y u 0 L ≤
      Metric.infDist x (wells P)^2/2 + C*HeatSelection.defect P W u y 0 L

theorem local_block (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) :
    ∃ L ε κ C : ℝ, 1 ≤ L ∧ 0 < ε ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧ block P W S L ε κ C := by
  obtain ⟨L,K,ε,hL,_,hε,he⟩ := small_capture hp hw hm h hS
  obtain ⟨B,M,δ,_,_,hδ,hc⟩ := continue_prefix hp hw hm h hS
  have hl := zero_lt_one.trans_le hL
  obtain ⟨κ,C,hκ,hκ',hC,hh⟩ := collect_block (by positivity : 0 ≤ L*3*M^2)
    (by positivity : 0 < 2/δ) hε K
  refine ⟨L,ε,κ,C,hL,hε,hκ,hκ',hC,?_⟩
  intro x u y hy hx
  obtain ⟨b,hb,hd⟩ := hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty x
  rw [dist_eq_norm] at hd
  obtain ⟨a,ha,_,hi,hmax⟩ := hy.maximum b
  have ht := Metric.infDist_le_dist_of_mem (x := y L) hb
  rw [dist_eq_norm] at ht
  rw [hd]
  exact hh Metric.infDist_nonneg (ht.trans (hi L (right_mem_Icc.mpr hl.le)))
    (hy.heat.defect_nonneg hp hw le_rfl hl.le le_rfl)
    ((hc.cost hδ hy hb ha hi).trans_eq (by ring)) (fun h₁ =>
      he hy hb (hd.symm.le.trans hx) h₁ hi hmax)

end Coercive

end HeatRigidity
