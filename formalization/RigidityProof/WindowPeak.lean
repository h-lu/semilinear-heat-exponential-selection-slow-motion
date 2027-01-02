module

public import RigidityProof.PowerStep
public import RigidityProof.Samples

/-!
## Selecting a weighted interior maximum for the observation estimate
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Metric
variable {T S K A r c s t : ℝ} {hp : Model P} {x : H g} {u : Input g} {y p : Path g}

def powerWindows (P : Problem g) (K r : ℝ) (y : Path g) : Prop :=
  ∀ l : ℕ, (l:ℝ)+1 ≤ r → window P y l ≤ K/(1+min (l:ℝ) (r-l-1))^power P

def recovers (hp : Model P) (S K : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {T x u y p r}, System hp T x u y p S → r ∈ Icc 0 T →
    powerWindows P K r y → ∀ t ∈ Icc 0 r, joint P (y t) (p t) ≤ profile (power P) A r t

def gauge (r t : ℝ) := 1+min t (r-t)

theorem gauge_one (ht : t ∈ Icc 0 r) : 1 ≤ gauge r t :=
  le_add_of_nonneg_right (le_min ht.1 (sub_nonneg.mpr ht.2))

theorem gauge_pos (ht : t ∈ Icc 0 r) : 0 < gauge r t := zero_lt_one.trans_le (gauge_one ht)

theorem peak_exists (h : System hp T x u y p S) (hr : r ∈ Icc 0 T)
    (ht : t ∈ Icc 0 r) (ha : profile (power P) A r t < joint P (y t) (p t)) :
    ∃ c ∈ Icc 0 r, A < joint P (y c) (p c)*(gauge r c)^power P ∧
      ∀ s ∈ Icc 0 r, joint P (y s) (p s)*(gauge r s)^power P ≤
        joint P (y c) (p c)*(gauge r c)^power P := by
  have hc := ((joint_cont h).mono (Icc_subset_Icc le_rfl hr.2)).mul
    (show ContinuousOn (fun w => gauge r w ^ power P) (Icc 0 r) by unfold gauge; fun_prop)
  obtain ⟨c,hc,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.1) hc
  exact ⟨c,hc,((div_lt_iff₀ (pow_pos (gauge_pos ht) (power P))).mp ha).trans_le
    (he ht),fun _ hs => he hs⟩

/-- One centered finite solution in the contradiction sequence. -/
structure WindowPeak (hp : Model P) (S : ℝ) where
  T : ℝ
  x : H g
  u : Input g
  y : Path g
  p : Path g
  sys : System hp T x u y p S
  c : ℝ
  b : H g
  well : b ∈ wells P
  near : infDist (y c) (wells P) = dist (y c) b
  amp : ℝ
  pos : 0 < amp
  center : joint P (y c) (p c) = amp

namespace WindowPeak

def width (w : WindowPeak hp S) (L : ℝ) : Prop :=
  0 < w.c-L ∧ w.c+L ≤ w.T ∧
  ∀ t ∈ Icc (w.c-L) (w.c+L), joint P (w.y t) (w.p t) ≤ 2^power P * w.amp

def tiny (w : WindowPeak hp S) (L η : ℝ) : Prop :=
  ∀ l : ℕ, (l:ℝ) ∈ Icc (w.c-L) (w.c+L) → window P w.y l ≤ η*w.amp

theorem rescale {a d v D : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hD : D ≤ 2*d)
    (he : v*d^n ≤ a*D^n) (h : 0 ≤ D) :
    v ≤ 2^n * a := by
  apply le_of_mul_le_mul_right _ (pow_pos hd n)
  rw [mul_comm _ a,mul_assoc,← mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hD _) ha)

theorem select (hn : ¬recovers hp S K) (hK : 0 < K) (n : ℕ) :
    ∃ w : WindowPeak hp S, w.width n ∧ w.tiny n (Interpolation.mesh n) := by
  obtain ⟨B,hB,hb⟩ := joint_bdd hp S
  let η := Interpolation.mesh n
  have hη : 0 < η := Interpolation.mesh_pos _
  let A := B*(2*((n:ℝ)+2))^power P + 2^power P*K/η
  have hA : 0 < A := by unfold A; positivity
  unfold recovers at hn
  push Not at hn
  obtain ⟨T,x,u,y,p,r,h,hr,hw,t,ht,he⟩ := hn A hA
  obtain ⟨c,hc,hi,hm⟩ := peak_exists h hr ht he
  let a := joint P (y c) (p c)
  have hg := gauge_pos hc
  have ha : 0 < a := pos_of_mul_pos_left (hA.trans hi) (pow_pos hg _).le
  have h₁ : 2*((n:ℝ)+2) < gauge r c := by
    by_contra! hh
    have hi' : B*(2*((n:ℝ)+2))^power P ≤ A := le_add_of_nonneg_right (by positivity)
    have hv := mul_le_mul (hb h c ⟨hc.1,hc.2.trans hr.2⟩)
      (pow_le_pow_left₀ hg.le hh (power P)) (by positivity) hB.le
    exact (hi.not_ge (hv.trans hi'))
  have hl : gauge r c ≤ 1+c := add_le_add_right (min_le_left ..) _
  have hu : gauge r c ≤ 1+(r-c) := add_le_add_right (min_le_right ..) _
  obtain ⟨b,hb,he⟩ := hp.wells_compact.exists_infDist_eq_dist hp.wells_nonempty (y c)
  refine ⟨⟨T,x,u,y,p,h,c,b,hb,he,a,ha,rfl⟩,⟨?_,?_,?_⟩,?_⟩
  · change 0 < c-n; linarith [Nat.cast_nonneg (α := ℝ) n]
  · change c+n ≤ T; linarith [hr.2,Nat.cast_nonneg (α := ℝ) n]
  · change ∀ z ∈ Icc (c-n) (c+n), joint P (y z) (p z) ≤ 2^power P * a
    rintro z ⟨hz,hz'⟩
    have hv : z ∈ Icc 0 r := ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],
      by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    exact rescale ha.le (gauge_pos hv) (by unfold gauge at *; rcases min_choice z (r-z)
      with e|e <;> rw [e] <;> linarith) (hm z hv) hg.le
  change ∀ l : ℕ, (l:ℝ) ∈ Icc (c-n) (c+n) → window P y l ≤ η*a
  rintro l ⟨hl₁,hl₂⟩
  have ht : (l:ℝ)+1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let d := 1+min (l:ℝ) (r-l-1)
  have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one
    (le_min (Nat.cast_nonneg _) (by linarith))
  have hd' : gauge r c ≤ 2*d := by
    unfold d
    rcases min_choice (l:ℝ) (r-l-1) with e|e <;> rw [e] <;> linarith
  have hh : 2^power P*K/η ≤ A := le_add_of_nonneg_left (by positivity)
  have hi' : 2^power P*K ≤ a*gauge r c^power P*η := (div_le_iff₀ hη).mp (hh.trans hi.le)
  refine (hw l ht).trans ((div_le_iff₀ (pow_pos hd _)).mpr ?_)
  apply le_of_mul_le_mul_left _ (pow_pos two_pos (power P))
  have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hd' (power P))
    (show 0 ≤ a*η by positivity)
  rw [mul_pow] at he'
  linarith only [hi',he']

end WindowPeak

end HeatRigidity
