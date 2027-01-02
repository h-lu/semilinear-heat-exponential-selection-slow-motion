module

public import RigidityProof.Joint

/-!
## Power decay with one fixed label. The loss of a single power in Proposition 4.3.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {r s t A B : ℝ} {n : ℕ}

theorem power_step (hn : 1 ≤ n) (ht : 0 ≤ t) (hA : 0 ≤ A) :
    A/(1+t)^(n+1) + 2*A/(1+(t+1))^n ≤ 2*A/(1+t)^n := by
  have ha : 0 < 1+t := by linarith
  have hb : 0 < 1+(t+1) := by linarith
  have h₁ := pow_le_pow_of_le_one (div_nonneg ha.le hb.le)
    ((div_le_one hb).mpr (by linarith)) hn
  rw [pow_one,div_pow,div_le_div_iff₀ (by positivity) hb] at h₁
  rw [pow_succ]
  field_simp
  have h₂ : (1+t)^n*(1+(t+1)) ≤ (1+t)*(1+(t+1))^n := h₁
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*A*(1+t) by positivity),
    mul_nonneg (show 0 ≤ A*(1+(t+1))^n by positivity) ht]

theorem power_sum {Y : ℝ → H g} {b : H g} (hn : 1 ≤ n) (hA : 0 ≤ A)
    (he : ‖Y r-b‖ ≤ A/(1+r)^(n+1))
    (hf : ∀ a t : ℝ, 0 ≤ a → a ≤ t → t ≤ r → t-a ≤ 1 →
      ‖Y a-Y t‖ ≤ A/(1+a)^(n+1)) (ht : t ∈ Icc 0 r) :
    ‖Y t-b‖ ≤ 2*A/(1+t)^n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (r-t)
  induction m generalizing t with
  | zero => norm_num at hm; linarith [ht.2]
  | succ m ih =>
    by_cases hw : r-t ≤ 1
    · have h₁ : 1 ≤ 1+t := by linarith [ht.1]
      have hr := he.trans (div_le_div_of_nonneg_left hA (by have := ht.1; positivity)
        (pow_le_pow_left₀ (zero_le_one.trans h₁) (by linarith [ht.2] : 1+t ≤ 1+r) (n+1)))
      have hd := hf t r ht.1 ht.2 le_rfl hw
      refine (norm_sub_le_norm_sub_add_norm_sub (Y t) (Y r) b).trans ((add_le_add hd hr).trans ?_)
      rw [← add_div,← two_mul]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
        (pow_le_pow_right₀ h₁ (by omega))
    have hu : t+1 ≤ r := by linarith
    have hi := ih ⟨by linarith [ht.1],hu⟩ (by push_cast at hm; linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub (Y t) (Y (t+1)) b).trans ((add_le_add
      (hf t (t+1) ht.1 (by linarith) hu (by linarith)) hi).trans (power_step hn ht.1 hA))

def profile (n : ℕ) (A r t : ℝ) : ℝ := A/(1+min t (r-t))^n

theorem profile_le (hA : 0 ≤ A) (hs : 0 ≤ s) (hl : s ≤ t) (hr : s ≤ r-t) :
    profile n A r t ≤ A/(1+s)^n :=
  div_le_div_of_nonneg_left hA (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (le_min hl hr) _) _)

theorem profile_mono (ht : t ∈ Icc 0 r) (hA : A ≤ B) :
    profile n A r t ≤ profile n B r t := by
  have h₀ := le_min ht.1 (sub_nonneg.mpr ht.2)
  exact div_le_div_of_nonneg_right hA (by positivity)

theorem profile_left (ht : t ≤ r/2) : profile n A r t = A/(1+t)^n := by
  rw [profile,min_eq_left (by linarith : t ≤ r-t)]

theorem profile_right (ht : r/2 ≤ t) : profile n A r t = A/(1+(r-t))^n := by
  rw [profile,min_eq_right (by linarith : r-t ≤ t)]


open Bounds

variable {T S : ℝ} {hp : Model P} {x : H g} {u : Input g} {y p : Path g}

theorem joint_profile (h : System hp T x u y p S) (hn : 1 ≤ n) (hA : 0 ≤ A)
    (hr : r ∈ Icc 0 T) (hj : ∀ t ∈ Icc 0 r, joint P (y t) (p t) ≤ profile (n+1) A r t) :
    ∃ b ∈ wells P, ∀ t ∈ Icc 0 r,
      ‖y t-b‖ ≤ profile n (2*((1+3*Cs P)*A)) r t := by
  have hm : r/2 ∈ Icc 0 r := ⟨by linarith [hr.1],by linarith [hr.1]⟩
  obtain ⟨b,hb,hb',_⟩ := joint_nearest hp (y (r/2)) (p (r/2))
  have hc := Cs_pos hp
  have hh := hb'.trans ((hj _ hm).trans (profile_mono hm
    (show A ≤ (1+3*Cs P)*A from le_mul_of_one_le_left hA (by linarith))))
  rw [profile_left le_rfl] at hh
  have hu (i s t : ℝ) (hi : 0 ≤ i) (hs : i ≤ s) (hst : s ≤ t) (ht : i ≤ r-t) (hl : t-s ≤ 1) :
      ‖y s-y t‖ ≤ (1+3*Cs P)*A/(1+i)^(n+1) := by
    rw [mul_div_assoc]
    exact joint_short h (hi.trans hs) hst (le_trans (by linarith) hr.2) hl
      fun w hw => (hj w ⟨by linarith [hw.1],by linarith [hw.2]⟩).trans
        (profile_le hA hi (hs.trans hw.1) (by linarith [hw.2]))
  refine ⟨b,hb,fun t ht => ?_⟩
  rcases le_total t (r/2) with hl|hl
  · rw [profile_left hl]
    exact power_sum hn (by positivity) hh
      (fun a t ha hat ht he => hu a a t ha le_rfl hat (by linarith) he) ⟨ht.1,hl⟩
  rw [profile_right hl]
  have H := power_sum (Y := fun w => y (r-w)) (b := b) (r := r/2)
    (A := (1+3*Cs P)*A) hn (by positivity)
    (by rwa [show r-r/2 = r/2 by ring])
    (fun a t ha hat ht he => by
      rw [norm_sub_rev]
      exact hu a (r-t) (r-a) ha (by linarith) (by linarith) (by linarith) (by linarith))
    (show r-t ∈ Icc 0 (r/2) from ⟨by linarith [ht.2],by linarith⟩)
  rwa [sub_sub_cancel] at H

end HeatRigidity
