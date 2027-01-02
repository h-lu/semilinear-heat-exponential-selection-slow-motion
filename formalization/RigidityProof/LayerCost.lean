module

public import RigidityProof.WindowPrice

/-!
## Accounting for the actual state at the finite cut
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Bounds
variable {k : ℕ} {s t d r R T : ℝ} {x b : H g} {u : Input g} {y : Path g}

def capReplay (hp : Model P) :=
  P.β / gap g * (vΩ g*cap P + ‖target hp‖ + L P)

theorem capReplay_nonneg (hp : Model P) : 0 ≤ capReplay hp :=
  mul_nonneg (div_nonneg hp.beta_pos.le (gap_pos hp.geometry).le)
    (add_nonneg (add_nonneg (mul_nonneg (vΩ_nonneg _) (zero_le_one.trans (cap_one hp)))
      (norm_nonneg _)) (L_pos hp).le)

theorem replay_at_label (hp : Model P) (hb : b ∈ wells P)
    (hy : Heat P T x u y) (hc : Capped P u y 0 T) :
    |finiteExcess P T b u - (cost P T u y - m P*T)| ≤ capReplay hp * ‖x-b‖ := by
  have hh : StateBound y T (vΩ g*cap P) := fun _ hr => state_norm (inCap_bound (hc.1 _ hr))
  have hx := hc.1 0 (left_mem_Icc.mpr hy.1)
  rw [hy.2.2.2.1] at hx
  have hi := hy.replay (flow_heat hp hy.1 b hy.2.1) hp hh
    ((dist_eq_norm x b).symm ▸ cap_distance hp hx hb)
  rw [dist_eq_norm] at hi
  rwa [finiteExcess,sub_sub_sub_cancel_right,abs_sub_comm]

theorem optimal_split (hp : Model P) (ho : Optimal P T x u y) (hs : s ∈ Icc 0 T) :
    action P u y 0 s - m P*s + (action P u y s T - m P*(T-s)) = excessValue P x T := by
  have he := ho.1.action_add hp le_rfl hs.1 hs.2 le_rfl
  rw [show action P u y 0 T = cost P T u y from rfl,ho.cost_eq] at he
  unfold excessValue
  linarith only [he]

theorem Layer.leftCost (l : Layer P k (Bounds.delay g R) r T x u y)
    (hp : Model P) (hk : 8 ≤ k) (hx : x ∈ initialBall g R)
    (hb : LeftAt P k (Bounds.delay g R) r y b) (hw : wide P r) :
    let s := Bounds.delay g R+r/2
    entryPrice P k R x b + excessValue P b (T-s) ≤ excessValue P x T +
      capReplay hp * ‖y s-b‖ + entryConstant hp k R * taper (priceRate P k) s := by
  intro s
  have hs : s ∈ Icc 0 T := by unfold s; constructor <;> linarith only [l.width,l.delay,l.span]
  have ht := l.opt.1.part hp.geometry hs.1 hs.2 le_rfl
  have hh := entry_window hp hk hx hb.1 (l.opt.1.restrict hp.geometry hs.1 hs.2)
    (l.inputLeft hp hk hx hb hw)
  have hc := l.cap.part (by unfold s; linarith only [l.width] : Bounds.delay g R ≤ s)
    (le_refl T)
  have hi := (abs_le.mp (replay_at_label hp hb.1 ht (hc.shift hs.2))).2
  rw [part_cost] at hi
  have hf : excessValue P b (T-s) ≤ finiteExcess P (T-s) b (offset s u) :=
    sub_le_sub (Heat.value_le (flow_heat hp ht.1 b ht.2.1) hp) le_rfl
  change entryPrice P k R x b ≤ action P u y 0 s - m P*s + _ at hh
  linarith only [hh,hi,hf,optimal_split hp l.opt hs]

theorem Layer.rightCost (l : Layer P k d r T x u y) (hp : Model P) (hk : 8 ≤ k)
    (hx : BoundedBy x R) (hb : RightAt P k T r y b) :
    exitPrice P k b ≤ action P u y (T-r/2) T - m P*(r/2) +
      capReplay hp * ‖y (T-r/2)-b‖ + exitConstant hp k * taper (priceRate P k) (r/2) := by
  have h₁ : d ≤ T-r/2 := by linarith only [l.width,l.span]
  have h₂ : T-r/2 ≤ T := by linarith only [l.width]
  have hs := l.delay.trans h₁
  have hu : MemLp (offset T u) 2 (dt (-(r/2)) 0) :=
    (l.opt.1.2.1.mono_measure (dt_mono (by rwa [← sub_eq_add_neg] : 0 ≤ T+ -(r/2))
      (by simp : T+0 ≤ T))).comp_measurePreserving (dt_offset T (-(r/2)) 0)
  have hi := exit_window hp hk hb.1 (half_pos l.pos).le hu (by
    rw [← neg_div]; exact l.inputRight hp hk hx hb)
  rw [show offset (-(r/2)) (offset T u) = offset (T-r/2) u by
    ext1; simp only [offset,sub_eq_add_neg,add_assoc]] at hi
  have hh := (abs_le.mp (replay_at_label hp hb.1 (l.opt.1.part hp.geometry hs h₂ le_rfl)
    ((l.cap.part h₁ le_rfl).shift h₂))).2
  rw [part_cost,sub_sub_cancel] at hh
  linarith only [hi,hh]

end HeatRigidity
