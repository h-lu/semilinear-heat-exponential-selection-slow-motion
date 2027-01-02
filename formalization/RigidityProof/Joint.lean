module

public import RigidityProof.LeftPrice
public import RigidityProof.UnitMotion

/-!
## Section 4. Distance to the steady state and adjoint graph in the maximum norm
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds Metric
variable {x b q : H g} {u : Input g} {y p : Path g} {T S s t a : ℝ} {hp : Model P}

def joint (P : Problem g) (x q : H g) : ℝ :=
  infDist (x,q) ((fun b => (b,steadyPrice P b)) '' wells P)

theorem joint_nonneg (P : Problem g) (x q : H g) : 0 ≤ joint P x q :=
  infDist_nonneg

theorem joint_le (hb : b ∈ wells P) (x q : H g) :
    joint P x q ≤ max ‖x-b‖ ‖q-steadyPrice P b‖ := by
  rw [← dist_eq_norm,← dist_eq_norm]
  change joint P x q ≤ dist (x,q) (b,steadyPrice P b)
  exact infDist_le_dist_of_mem (mem_image_of_mem (fun c => (c,steadyPrice P c)) hb)

theorem joint_nearest (hp : Model P) (x q : H g) :
    ∃ b ∈ wells P, ‖x-b‖ ≤ joint P x q ∧ ‖q-steadyPrice P b‖ ≤ joint P x q := by
  have hc : ContinuousOn (steadyPrice P) (wells P) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨_,(d₀_pos hp).le⟩)
      (fun a ha b hb => by rw [dist_eq_norm,dist_eq_norm]; exact price_slope hp ha hb)).continuousOn
  obtain ⟨_,⟨b,hb,rfl⟩,he⟩ :=
    (hp.wells_compact.image_of_continuousOn (continuousOn_id.prodMk hc)).exists_infDist_eq_dist
      (hp.wells_nonempty.image _) (x,q)
  refine ⟨b,hb,?_⟩
  change _ = max (dist x b) (dist q (steadyPrice P b)) at he
  unfold joint
  rw [← dist_eq_norm,← dist_eq_norm]
  exact max_le_iff.mp he.ge

theorem state_le_joint (hp : Model P) (x q : H g) :
    infDist x (wells P) ≤ joint P x q := by
  obtain ⟨b,hb,he,_⟩ := joint_nearest hp x q
  rw [← dist_eq_norm] at he
  exact (infDist_le_dist_of_mem hb).trans he

theorem joint_price (hp : Model P) (hb : b ∈ wells P) (x q : H g) :
    ‖q-steadyPrice P b‖ ≤ joint P x q + d₀ P * (joint P x q + ‖x-b‖) := by
  obtain ⟨c,hc,hy,hp'⟩ := joint_nearest hp x q
  refine (norm_sub_le_norm_sub_add_norm_sub q (steadyPrice P c) _).trans
    (add_le_add hp' ((price_slope hp hc hb).trans (mul_le_mul_of_nonneg_left ?_ (d₀_pos hp).le)))
  rw [norm_sub_rev x] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub c x _).trans (add_le_add_left hy _)

theorem joint_cont (h : System hp T x u y p S) :
    ContinuousOn (fun t => joint P (y t) (p t)) (Icc 0 T) :=
  (continuous_infDist_pt _).comp_continuousOn (h.state.2.2.1.prodMk h.adj.1)

theorem joint_bdd (hp : Model P) (S : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T x u y p}, System hp T x u y p S →
      ∀ t ∈ Icc 0 T, joint P (y t) (p t) ≤ A := by
  obtain ⟨b,hb⟩ := hp.wells_nonempty
  refine ⟨1+|S| *‖ones g‖+‖b‖+‖steadyPrice P b‖,by positivity,?_⟩
  intro T x u y p h t ht
  apply (joint_le hb _ _).trans
  have hs := mul_le_mul_of_nonneg_right (le_abs_self S) (norm_nonneg (ones g))
  apply max_le
  · linarith only [norm_sub_le (y t) b,(h.stateBound t ht).norm_le,hs,norm_nonneg (steadyPrice P b)]
  · linarith only [norm_sub_le (p t) (steadyPrice P b),(h.adjBound t ht).norm_le,hs,norm_nonneg b]

theorem joint_short (h : System hp T x u y p S) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hl : t-s ≤ 1) (ha : ∀ r ∈ Icc s t, joint P (y r) (p r) ≤ a) :
    ‖y s-y t‖ ≤ (1+3*Cs P)*a := by
  have hz : Segment P u y s t := h.state.part hp.geometry hs hst ht
  obtain ⟨b,hb,hy,_⟩ := joint_nearest hp (y s) (p s)
  have h₀ := ha s (left_mem_Icc.mpr hst)
  have h₁ := (joint_nonneg P _ _).trans h₀
  have hd : dissipation P y u s t ≤ 2*a^2 := by
    refine (integral_mono_ae (hz.integrable hp) (integrable_const (2*a^2)) ?_).trans ?_
    · filter_upwards [dt_ae_closed s t,ae_mono (dt_mono hs ht) h.input] with r hr he
      obtain ⟨c,hc,hw,hq⟩ := joint_nearest hp (y r) (p r)
      rw [two_mul]
      exact (pairDistSq_le (steadyInput_mem hc) _ _).trans (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (hw.trans (ha r hr)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) ((feedback_le hp hc he).trans (hq.trans (ha r hr))) 2))
    · rw [integral_const,dt_univ hst,smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hl
  have hr : Real.sqrt (dissipation P y u s t) ≤ 2*a :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hd,sq_nonneg a]⟩
  have hv := hz.short hp hb (by linarith)
  have hw := norm_sub_le_norm_sub_add_norm_sub (y s) b (y t)
  rw [norm_sub_rev b] at hw
  linarith only [hw,hy,h₀,hv,mul_le_mul_of_nonneg_left (add_le_add (hy.trans h₀) hr) (Cs_pos hp).le]


theorem joint_forward (h : System hp T x u y p S) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (ha : ∀ r ∈ Icc s t, joint P (y r) (p r) ≤ a) :
    ‖y s-y t‖ ≤ (1+3*Cs P)*a*(1+(t-s)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t-s)
  induction n generalizing s with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases hl : t-s ≤ 1
    · have h₀ := (joint_nonneg P _ _).trans (ha s (left_mem_Icc.mpr hst))
      have hc := Cs_pos hp
      exact (joint_short h hs hst ht hl ha).trans (le_mul_of_one_le_right
        (by positivity) (by linarith))
    have hst' : s+1 ≤ t := by linarith
    have hh : s ≤ s+1 := by linarith
    have he := ih (hs.trans hh) hst' (fun r hr => ha _ (Icc_subset_Icc hh le_rfl hr))
      (by push_cast at hn; linarith)
    have hf := joint_short h hs hh (hst'.trans ht) (by linarith)
      (fun r hr => ha _ (Icc_subset_Icc le_rfl hst' hr))
    linarith only [hf,he,norm_sub_le_norm_sub_add_norm_sub (y s) (y (s+1)) (y t)]

end HeatRigidity
