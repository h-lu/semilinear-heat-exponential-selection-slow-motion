module

public import RigidityProof.PhaseLimit
public import RigidityProof.ThinWindows

/-!
## Compactness of centered solutions on the whole line, with at most linear growth
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Hamilton Bounds

namespace WindowPeak
variable {S L t : ℝ} {hp : Model P} {w : WindowPeak hp S} {W : ℕ → WindowPeak hp S}

def Z (w : WindowPeak hp S) (t : ℝ) :=
  scale P w.b w.amp (phase w.y w.p (w.c+t))

def F (w : WindowPeak hp S) := Hamilton.force hp w.b w.amp ∘ w.Z

theorem width.range (h : w.width L) (ht : t ∈ Icc (-L) L) :
    w.c+t ∈ Icc 0 w.T :=
  ⟨by linarith [h.1,ht.1],by linarith [h.2.1,ht.2]⟩

theorem width.mem (h : w.width L) (ht : t ∈ Icc (-L) L) :
    lift P w.b w.amp (w.Z t) ∈ box g (size P |S|) := by
  rw [Z,lift_scale w.pos]
  exact PairBound.mono (phase_mem w.sys (h.range ht)) ((le_abs_self S).trans (le_max_left ..))

theorem width.arc (h : w.width L) (hL : 0 < L) : Arc 0 (Icc (-L) L) w.Z w.F := by
  have hi := system_arc w.sys h.1 (by linarith : w.c-L < w.c+L) h.2.1
  have hh : Icc (-L) L ⊆ (fun t => w.c+t) ⁻¹' Icc (w.c-L) (w.c+L) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact arc_scale hp w.well w.pos ((hi.shift w.c).mono hh)

def J (P : Problem g) : ℝ := 2^power P
def Y (P : Problem g) := 1+(1+3*Cs P)*J P
def C (P : Problem g) := Y P+J P+d₀ P*(J P+Y P)

theorem J_pos (P : Problem g) : 0 < J P := pow_pos two_pos _
theorem Y_pos (hp : Model P) : 0 < Y P := by
  have hc := Cs_pos hp
  unfold Y J
  positivity

theorem C_pos (hp : Model P) : 0 < C P := by
  have h₁ := J_pos P
  have h₂ := Y_pos hp
  have h₃ := d₀_pos hp
  unfold C
  positivity

theorem width.motion (h : w.width L) (ht : t ∈ Icc (-L) L) :
    ‖w.y (w.c+t)-w.y w.c‖ ≤ (1+3*Cs P)*(J P*w.amp)*(1+|t|) := by
  rcases le_total t 0 with hl|hl
  · rw [abs_of_nonpos hl,show -t = w.c-(w.c+t) by ring]
    exact joint_forward w.sys (h.range ht).1 (by linarith) (by linarith [h.2.1,ht.1])
      fun r hr => h.2.2 _ (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.1]) hr)
  rw [abs_of_nonneg hl,norm_sub_rev]
  have he := joint_forward w.sys (s := w.c) (t := w.c+t) (by linarith [h.1,ht.2])
    (by linarith) (h.range ht).2 (fun r hr =>
      h.2.2 _ (Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2]) hr))
  rwa [add_sub_cancel_left] at he

theorem width.norm (h : w.width L) (ht : t ∈ Icc (-L) L) :
    ‖w.Z t‖ ≤ C P*(1+|t|) := by
  let D := w.amp*(1+|t|)
  have hd := w.pos
  have hj := J_pos P
  have hy := Y_pos hp
  have hc := d₀_pos hp
  have hd' : w.amp ≤ D := le_mul_of_one_le_right hd.le (le_add_of_nonneg_right (abs_nonneg _))
  have hn : 0 ≤ D := hd.le.trans hd'
  have h₁ : ‖w.y (w.c+t)-w.b‖ ≤ Y P*D := by
    have hv := h.motion ht
    have hm := norm_sub_le_norm_sub_add_norm_sub (w.y (w.c+t)) (w.y w.c) w.b
    unfold Y D
    unfold D at hd'
    linarith only [hv,hm,w.near_le,hd']
  have h₂ : joint P (w.y (w.c+t)) (w.p (w.c+t)) ≤ J P*D :=
    (h.2.2 _ ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans (mul_le_mul_of_nonneg_left hd' hj.le)
  have h₃ := (joint_price hp w.well (w.y (w.c+t)) (w.p (w.c+t))).trans
    (add_le_add h₂ (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) hc.le))
  rw [Z,Hamilton.scale,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hd,inv_mul_le_iff₀ hd,
    mul_left_comm w.amp,Prod.norm_def]
  simp only [phase,label,Prod.fst_sub,Prod.snd_sub,neg_sub_neg,
    norm_sub_rev (steadyPrice P w.b)]
  change _ ≤ C P * D
  unfold C
  exact max_le (by linarith only [h₁,mul_nonneg hj.le hn,mul_nonneg (mul_nonneg hc.le (add_nonneg hj.le hy.le)) hn])
    (by linarith only [h₃,mul_nonneg hy.le hn])

theorem norm_center (w : WindowPeak hp S) : 1 ≤ ‖w.Z 0‖ := by
  rw [Z,Hamilton.scale,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos w.pos,
    le_inv_mul_iff₀ w.pos,mul_one,Prod.norm_def]
  simp only [phase,label,add_zero,Prod.fst_sub,Prod.snd_sub,neg_sub_neg,
    norm_sub_rev (steadyPrice P w.b)]
  rw [← w.center]
  exact joint_le w.well _ _

theorem flat.bounds (h : flat W) (hL : 0 < L) :
    ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ ∀ᶠ i in atTop,
      Arc 0 (Icc (-L) L) (W i).Z (W i).F ∧
      (∀ t ∈ Icc (-L) L, ‖(W i).Z t‖ ≤ R) ∧ (∀ t ∈ Icc (-L) L, ‖(W i).F t‖ ≤ M) := by
  obtain ⟨K,hK,hk⟩ := force_estimate hp (size P |S|)
  have hc := C_pos hp
  refine ⟨C P*(1+L),K*(C P*(1+L)),by positivity,by positivity,?_⟩
  filter_upwards [h.1 L] with i hi
  have hr : ∀ t ∈ Icc (-L) L, ‖(W i).Z t‖ ≤ C P*(1+L) := fun t ht =>
    (hi.norm ht).trans (mul_le_mul_of_nonneg_left (add_le_add_right (abs_le.mpr ht) _) hc.le)
  exact ⟨hi.arc hL,hr,fun t ht => (hk (W i).pos (mem_size hp (W i).well _) (hi.mem ht)).trans
    (mul_le_mul_of_nonneg_left (hr t ht) hK.le)⟩

theorem flat.compact (h : flat W) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ X, OnIntervals univ (Z ∘ W ∘ σ) X := by
  suffices hh : CompactBound univ (Z ∘ W) (F ∘ W) from hh.entire hp.geometry
  intro a b hab _
  let L := max |a| |b| + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨R,M,_,_,he⟩ := h.bounds hL
  have hi : Icc a b ⊆ Icc (-L) L := Icc_subset_Icc
    (by unfold L; linarith [neg_le_abs a,le_max_left |a| |b|])
    (by unfold L; linarith [le_abs_self b,le_max_right |a| |b|])
  exact ⟨R,M,he.mono fun _ hh => ⟨hh.1.mono hi,fun _ ht => hh.2.1 _ (hi ht),
    fun _ ht => hh.2.2 _ (hi ht)⟩⟩

end WindowPeak

end HeatRigidity
