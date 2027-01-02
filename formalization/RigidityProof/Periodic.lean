module

public import RigidityProof.Extension

/-!
## Comparison on a period and quadratic growth for stationary responses
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b c : H g} {a : U g} {u v : Input g} {y z : Path g}
  {s t T : ℝ} {k : ℕ} {φ : H g → ℝ}

theorem Capped.join (h : Capped P u y 0 s) (h' : Capped P v z 0 t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Capped P (joinAt s u v) (joinAt s y z) 0 (s+t) := by
  refine ⟨?_,join_input_le hs ht h.2 h'.2⟩
  intro r hr
  unfold joinAt
  split_ifs with hh
  · exact h.1 r ⟨hr.1,hh⟩
  · exact h'.1 _ ⟨sub_nonneg.mpr (le_of_not_ge hh),by linarith only [hr.2]⟩

theorem dissipation_congr (P : Problem g) (hy : y =ᵐ[dt 0 T] z) (hu : u =ᵐ[dt 0 T] v) :
    dissipation P y u 0 T = dissipation P z v 0 T := by
  apply integral_congr_ae
  filter_upwards [hy,hu] with r hr hu using by rw [hr,hu]

theorem dissipation_join (hp : Model P) (hy : Heat P s x u y) (hz : Heat P t (y s) v z) :
    dissipation P (joinAt s y z) (joinAt s u v) 0 (s+t) =
      dissipation P y u 0 s + dissipation P z v 0 t := by
  rw [← dissipation_add hp (hy.join hz hp) le_rfl hy.1
    (le_add_of_nonneg_right hz.1) le_rfl, ← dissipation_part _ _ _ s (s+t),
    add_sub_cancel_left,dissipation_congr P join_left_ae join_left_ae,
    dissipation_congr P join_right_ae join_right_ae]

theorem repeat_capped (hp : Model P) (hy : Loop P T u y) (hu : Capped P u y 0 T)
    {n : ℕ} (hn : 0 < n) :
    ∃ v z, Loop P (n*T) v z ∧ z 0 = y 0 ∧ Capped P v z 0 (n*T) ∧
      cost P (n*T) v z = n * cost P T u y ∧
      dissipation P z v 0 (n*T) = n * dissipation P y u 0 T := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨u,y,by simpa,rfl,by simpa,by simp,by simp⟩
  | succ n _ ih =>
    obtain ⟨v,z,hz,he,hv,hc,hd⟩ := ih
    obtain ⟨h,h'⟩ := hz.join hy hp he
    have hh : Heat P T (z (n*T)) u y := by rw [hz.2.2,he]; exact hy.2.1
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨_,_,h,(join_start hz.1.le).trans he,hv.join hu hz.1.le hy.1.le,
      by rw [h',hc,add_mul,one_mul],by rw [dissipation_join hp hz.2.1 hh,hd,add_mul,one_mul]⟩

theorem periodic_comparison (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k φ)
    (hy : Loop P T u y) (hu : Capped P u y 0 T) :
    1 / (k:ℝ) * dissipation P y u 0 T ≤ cost P T u y - m P * T := by
  obtain ⟨b,hb⟩ := hp.wells_nonempty
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*k*‖y 0-b‖^2) /
    (1 / (k:ℝ) * dissipation P y u 0 T - (cost P T u y - m P * T)))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (by positivity) hd.le) hn
  obtain ⟨v,z,hz,he,hv,ha,hD⟩ := repeat_capped hp hy hu (n := n) (by exact_mod_cast hn')
  have hi := extended_comparison hp hk hc hz.2.1 le_rfl hz.1.le le_rfl hv hb hb
  unfold account at hi
  rw [show action P v z 0 (n*T) = cost P (n*T) v z from rfl,ha,hD,hz.2.2,he] at hi
  linarith only [hi,(div_lt_iff₀ hd).mp hn]

theorem steady_growth (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k φ)
    (hy : Steady P x a) (hx : inCap P x) (ha : ‖a‖ ≤ (scales P).cap) :
    1 / (k:ℝ) * pairDistSq P x a ≤ running P x a - m P := by
  have h := periodic_comparison hp hk hc (hy.loop hp.geometry one_pos)
    ⟨fun _ _ => hx,Eventually.of_forall fun _ => ha⟩
  simpa only [cost_constant P x a zero_le_one,dissipation,integral_const,dt_univ zero_le_one,
    sub_zero,smul_eq_mul,one_mul,mul_one] using h

theorem charge_jet (hp : Model P) (hc : comparison P k φ)
    (hb : b ∈ wells P) (hd : c ∈ wells P) :
    φ b ≤ charge φ c (steadyPrice P c) b + k * ‖b-c‖^2 := by
  have ht := steadyTriple hp hb
  have hi := hc _ _ _ _ _ _ ht (steadyTriple hp hd) b (well_in_cap hp hb)
    0 ⟨le_rfl,by positivity⟩ _ _ (ht.1.1.heat hp.geometry le_rfl)
    (Eventually.of_forall fun _ => (le_add_of_nonneg_left zero_le_one).trans
      (input_in_cap hp ht.1))
  have he : charge φ b (steadyPrice P b) b = φ b := by simp [charge]
  simp only [dissipation,cost,dt_same,integral_zero_measure,mul_zero,he,sub_self,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at hi
  linarith only [hi]

end HeatRigidity
