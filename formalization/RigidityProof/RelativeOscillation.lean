module

public import RigidityProof.OscillationStep

/-!
## Uniform relative oscillation from the absolute power tail
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Axis

namespace Hamilton

variable {W : H g → ℝ} {A B S R L a d K s t : ℝ} {x y b c : H g} {hp : Model P}
  {X Y Z : ℝ → E g}

theorem room_oscillation (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) (hr : room hp W S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {X : ℝ → E g} {x b : H g} {a s t : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 < a → fits b X a →
      T ≤ s → T ≤ t → ‖(X t).1-(X s).1‖ ≤ ε*a := by
  obtain ⟨α,K,hα,hK,hd⟩ := double_ray hp hw hm h hS hr
  obtain ⟨q,A,B,hq,hq',hA,hB,hB',he,ha⟩ := oscillation_parameters P hε hα hK
  obtain ⟨T,hT,hu⟩ := absolute_oscillation h hS (by positivity : 0 < ε/2*B)
  have hbig {X : ℝ → E g} {x : H g} {a d s t : ℝ} (hx : Ray hp W S x X)
      (h₁ : B ≤ a) (h₂ : a ≤ 3*B) (h₃ : 0 < d) (h₄ : d^trackDegree P = a)
      (hs : T ≤ s) (ht : T ≤ t) : ‖(X t).1-(X s).1‖ ≤ (ε-A*d)*a := by
    have hi := ha d h₃ (h₄.trans_le h₂)
    exact (hu hx hs ht).trans (mul_le_mul (by linarith) h₁ hB.le (by linarith))
  have hi (n : ℕ) : ∀ {X : ℝ → E g} {x b : H g} {a d s t : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 < d → d^trackDegree P = a → fits b X a →
      B ≤ 2^n*a → a ≤ 3*B → T ≤ s → T ≤ t → ‖(X t).1-(X s).1‖ ≤ (ε-A*d)*a := by
    induction n with
    | zero =>
      intro X x b a d s t hx _ h₁ h₂ _ h₃ h₄ hs ht
      rw [pow_zero,one_mul] at h₃
      exact hbig hx h₃ h₄ h₁ h₂ hs ht
    | succ n ih =>
      intro X x b a d s t hx hb h₁ h₂ hf h₃ h₄ hs ht
      rcases le_total B a with hh|hh
      · exact hbig hx hh h₄ h₁ h₂ hs ht
      have hp' : 0 < a := h₂ ▸ by positivity
      obtain ⟨hk,y,Y,hy,hy',herr⟩ := hd hx hb h₁ h₂ (hh.trans hB') hf
      let c := (2+K*d)*a
      have hl : 2*a ≤ c := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hp'.le
      have hc : c ≤ 3*B := mul_le_mul (by linarith) hh hp'.le (by norm_num)
      obtain ⟨e,het,hce⟩ := amp_root P (by unfold c; positivity : 0 < c)
      have hq₀ := zero_lt_one.trans hq
      have hde : q*d ≤ e := by
        apply (pow_le_pow_iff_left₀ (by positivity) het.le (degree_pos P).ne').mp
        rw [mul_pow,h₂,hce]
        exact (mul_le_mul_of_nonneg_right hq' hp'.le).trans hl
      have h₅ : B ≤ 2^n*c := by
        rw [pow_succ,mul_assoc] at h₃
        exact h₃.trans (mul_le_mul_of_nonneg_left hl (by positivity))
      exact oscillation_step hε hA hK h₁ hp' hde het he
        (herr s (hT.le.trans hs)) (herr t (hT.le.trans ht)) (ih hy hb het hce hy' h₅ hc hs ht)
  refine ⟨T,hT,?_⟩
  intro X x b a s t hx hb ha' hf hs ht
  rcases le_total B a with h₁|h₁
  · exact (hu hx hs ht).trans (mul_le_mul (half_le_self hε.le) h₁ hB.le hε.le)
  obtain ⟨d,h₃,h₄⟩ := amp_root P ha'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/a) (by norm_num : (1:ℝ) < 2)
  exact (hi n hx hb h₃ h₄ hf ((div_lt_iff₀ ha').mp hn).le (by linarith) hs ht).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ha'.le)

end Hamilton

end HeatRigidity
