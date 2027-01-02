module

public import RigidityProof.Labels
public import RigidityProof.Mean

/-!
## Comparison of constrained exit prices with the original finite values
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {k : ℕ} {φ ψ W : H g → ℝ} {R T A : ℝ} {x b : H g}

theorem initial_nonneg (hg : Allowed g) (hx : BoundedBy x R) : 0 ≤ R := by
  have : NeZero (dx g) := ⟨fun he => by simpa [he] using dx_pos hg⟩
  obtain ⟨ξ,hξ⟩ := hx.exists
  exact (abs_nonneg _).trans hξ

theorem envelope_stationary (hp : Model P) (hk : 8 ≤ k) (hA : 0 ≤ A) (D : Set ℝ)
    (hb : b ∈ wells P) : enveloped P k A D b (fun _ => steadyInput P b) := by
  refine (enveloped_iff hp hk hb).2 ⟨aestronglyMeasurable_const,?_⟩
  filter_upwards with t
  rw [sub_self,norm_zero]
  exact mul_nonneg (amp_nonneg hA k) (taper_pos _ _).le

theorem stationary_density (hp : Model P) (hb : b ∈ wells P) :
    density P (fun _ => steadyInput P b) (fun _ => b) = 0 := by
  ext t
  exact sub_eq_zero.mpr ((mem_optima_iff hp).mp (steadyInput_mem hb)).2

theorem exit_nonpos (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) :
    exitPrice P k b ≤ 0 := by
  apply (exit_least hp hk hb).2
  refine ⟨_,fun _ => b,envelope_stationary hp hk (zero_le_one.trans (exitAmp_one hp)) _ hb,
    ⟨⟨‖b‖,fun _ _ => le_rfl⟩,fun _ ht => (steadyInput_mem hb).1.heat hp.geometry ht⟩,?_⟩
  rw [stationary_density hp hb]
  exact ⟨integrable_zero _ _ _,by simp⟩

theorem entry_nonpos (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) (hr : BoundedBy b R) :
    entryPrice P k R b b ≤ 0 := by
  apply (entry_least hp hk (initial_nonneg hp.geometry hr) hr hb).2
  refine ⟨_,fun _ => b,envelope_stationary hp hk (zero_le_one.trans (entryAmp_one hp R)) _ hb,
    fun _ ht => (steadyInput_mem hb).1.heat hp.geometry ht,?_⟩
  rw [stationary_density hp hb]
  exact ⟨integrable_zero _ _ _,by simp⟩

theorem succeeds.nonpos (hs : succeeds P k φ) (hp : Model P) (hb : b ∈ wells P) :
    φ b ≤ 0 := (hs.below hb).trans (exit_nonpos hp hs.1 hb)

def priceRate (P : Problem g) (k : ℕ) := slowRate g (speed P k)

theorem priceRate_pos (hp : Model P) (hk : 8 ≤ k) : 0 < priceRate P k :=
  slowRate_pos hp.geometry (speed_pos hp hk)

def exitConstant (hp : Model P) (k : ℕ) :=
  let C := amplitude k (scales P).exitAmp
  densitySize hp C 0 / priceRate P k + replaySize hp C * tailSize P C 0

theorem exit_upper (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) (ht : 0 ≤ T) :
    excessValue P b T ≤ exitPrice P k b + exitConstant hp k * taper (priceRate P k) T := by
  obtain ⟨u,y,hu,hy,_,he⟩ := (exit_least hp hk hb).1
  have hv := (enveloped_iff hp hk hb).mp hu
  have hl := exit_truncation hp hb (amp_nonneg (zero_le_one.trans (exitAmp_one hp)) k)
    (speed_pos hp hk) hv hy ht
  have hf := (flow_heat hp ht b (hy.2 T ht).2.1).value_le hp
  rw [he]
  unfold excessValue exitConstant priceRate
  dsimp only
  have h := (abs_le.mp hl).1
  unfold finiteExcess at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [hf,h]

theorem exit_lower (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P)
    (h : ∀ T : ℝ, 0 < T → A ≤ excessValue P b T) : A ≤ exitPrice P k b := by
  have ht := ((taper_tendsto (priceRate_pos hp hk)).const_mul (exitConstant hp k)).const_add
    (exitPrice P k b)
  rw [mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t hT
  exact (h t hT).trans (exit_upper hp hk hb hT.le)

theorem value_le_exit (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hk : 8 ≤ k) (hb : b ∈ wells P) : W b ≤ exitPrice P k b :=
  exit_lower hp hk hb fun T ht => (value_glb hp hm hw hb).1 ⟨T,ht,rfl⟩

theorem comparison_congr (he : EqOn φ ψ (wells P)) (hc : comparison P k φ) :
    comparison P k ψ := by
  intro b a p c d q hb hd x hx t ht u y hy hu
  unfold charge
  rw [← he (mem_wells_iff.mpr ⟨_,hb.1⟩),← he (mem_wells_iff.mpr ⟨_,hd.1⟩)]
  exact hc b a p c d q hb hd x hx t ht u y hy hu

theorem exit_succeeds (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k (exitPrice P k)) :
    succeeds P k (exitPrice P k) := by
  refine ⟨hk,(ends_defined hp k hk).2.1,hc,fun b hb => ?_⟩
  constructor
  · exact ⟨b,mem_connectedComponentIn hb,sub_self _⟩
  · rintro _ ⟨c,_,rfl⟩
    exact (sub_self _).ge

theorem succeeds.exit_comparison (hs : succeeds P k φ) (he : exitLabels P k φ = wells P) :
    comparison P k (exitPrice P k) :=
  comparison_congr (fun b hb => (show b ∈ exitLabels P k φ from he.symm ▸ hb).2.symm)
    hs.2.2.1

end HeatRigidity
