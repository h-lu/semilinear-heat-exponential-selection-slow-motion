module

public import RigidityProof.Cuts

/-!
## The time extension in §8 via one cut per strip of length 2k²
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {x b c : H g} {u : Input g} {y : Path g}
  {s t T l r : ℝ} {k : ℕ} {φ : H g → ℝ}

def Capped (P : Problem g) (u : Input g) (y : Path g) (s t : ℝ) : Prop :=
  (∀ r ∈ Icc s t, inCap P (y r)) ∧ ∀ᵐ r ∂dt s t, ‖u r‖ ≤ (scales P).cap

theorem Capped.part (h : Capped P u y s t) (hl : s ≤ l) (hr : r ≤ t) :
    Capped P u y l r :=
  ⟨fun _ ha => h.1 _ (Icc_subset_Icc hl hr ha),ae_mono (dt_mono hl hr) h.2⟩

theorem positive_index (hk : 8 ≤ k) : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)

private theorem strip_step (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k φ)
    (hy : Heat P T x u y) (hs : 0 ≤ s) (hb : b ∈ wells P)
    (n : ℕ) (ha : s ≤ l) (hn : l-s ≤ n*(2*(k:ℝ)^2)) (hl : l ≤ t) (ht : t ≤ T)
    (hd : t-l ≤ 2*(k:ℝ)^2) (hyu : Capped P u y s t) (hc' : c ∈ wells P) :
    2 / (k:ℝ) * dissipation P y u s t ≤
      account P k φ u y s t b c + 1 / (k:ℝ) * dissipation P y u s l := by
  have hk' := positive_index hk
  have hbase : ∀ {l t : ℝ} {c : H g}, s ≤ l → l ≤ t → t ≤ T →
      t-s ≤ 4*(k:ℝ)^2 → Capped P u y s t → c ∈ wells P →
      2 / (k:ℝ) * dissipation P y u s t ≤
      account P k φ u y s t b c + 1 / (k:ℝ) * dissipation P y u s l := by
    intro l t c hsl hlt ht hts hu hw
    exact (short_comparison hp hc hy hs (hsl.trans hlt) ht hu.2
      (hu.1 s (left_mem_Icc.mpr (hsl.trans hlt))) hts hb hw).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (dissipation_nonneg ..)))
  induction n generalizing l t c with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact hbase ha hl ht (by linarith only [hd,hn,sq_nonneg (k:ℝ)]) hyu hc'
  | succ n ih =>
    by_cases hz : l-s ≤ 2*(k:ℝ)^2
    · exact hbase ha hl ht (by linarith only [hd,hz]) hyu hc'
    let a := l - 2*(k:ℝ)^2
    have hsa : s ≤ a := by unfold a; linarith only [hz]
    have hal : a ≤ l := sub_le_self _ (by positivity)
    obtain ⟨w,hw,d,hwd,hcut⟩ := nearest_cut hp hy (hs.trans hsa) hal (hl.trans ht)
    have hsw := hsa.trans hw.1
    have hwt := hw.2.trans hl
    have h₁ := ih hsa (by rw [Nat.cast_succ] at hn; unfold a; linarith only [hn])
      hw.1 (hwt.trans ht) (by unfold a; linarith only [hw.2]) (hyu.part le_rfl hwt) hwd
    have h₂ := short_comparison hp hc hy (hs.trans hsw) hwt ht (hyu.part hsw le_rfl).2
      (hyu.1 w ⟨hsw,hwt⟩) (by have hw' := hw.1; unfold a at hw'; linarith only [hd,hw'])
      hwd hc'
    have h₃ : 2*k*‖y w-d‖^2 ≤ 1 / (k:ℝ)*dissipation P y u a l := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hk']
      unfold a at *
      linarith only [hcut]
    rw [← dissipation_add hp hy hs hsw hwt ht,mul_add,
      ← dissipation_add hp hy hs hsa hal (hl.trans ht),mul_add]
    linarith only [h₁,h₂,h₃,account_add hp hy hs hsw hwt ht k φ b d c]

theorem extended_comparison (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k φ)
    (hy : Heat P T x u y) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hyu : Capped P u y s t) (hb : b ∈ wells P) (hd : c ∈ wells P) :
    1 / (k:ℝ) * dissipation P y u s t ≤ account P k φ u y s t b c := by
  have hk' := positive_index hk
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s) / (2*(k:ℝ)^2))
  have h := strip_step hp hk hc hy hs hb n hst
    ((div_lt_iff₀ (by positivity)).mp hn).le le_rfl ht
    (by rw [sub_self]; positivity) hyu hd
  rw [show 2 / (k:ℝ) = 1 / (k:ℝ) + 1 / (k:ℝ) by ring,add_mul] at h
  exact le_of_add_le_add_right h

end HeatRigidity
