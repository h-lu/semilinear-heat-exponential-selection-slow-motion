module

public import RigidityProof.WindowCuts

/-!
## Replaying after deletion, with the sharp eigenvalue

Uses the comparison of running costs in HeatProof.Replay. Optimality of the
suffix supplies the Bellman identities at both cuts.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {T s t S D : ℝ} {x b : H g} {y z : Path g} {u : Input g}

theorem sharp_replay (hp : Model P) (hy : Heat P T x u y) (hz : Heat P T b u z)
    (hs : StateBound y T S) (hd : dist x b ≤ D) :
    |cost P T u y - cost P T u z| ≤ P.β * Bounds.τ g * (S + ‖target hp‖ + D) * dist x b := by
  let A := P.β * (S + ‖target hp‖ + D)
  have hA : 0 ≤ A := mul_nonneg hp.beta_pos.le
    (add_nonneg (add_nonneg (hs.nonneg hy.1) (norm_nonneg _)) (dist_nonneg.trans hd))
  unfold cost
  rw [← integral_sub (hy.running_integrable hp) (hz.running_integrable hp)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ r, A * (Real.exp (-(firstRate g*r))*dist x b) ∂dt 0 T := by
      refine integral_mono_ae ((hy.running_integrable hp).sub (hz.running_integrable hp)).abs
        ((show Continuous (fun r => A*(Real.exp (-(firstRate g*r))*dist x b)) by
          fun_prop).continuousOn.integrableOn_Icc) ?_
      filter_upwards [dt_ae_closed 0 T] with r hr
      exact (hp.running_diff (u r) (hs _ hr) ((hy.nonexpansive hz hp hr).trans hd)).trans
        (mul_le_mul_of_nonneg_left (sharp_contract hp hy hz hr) hA)
    _ ≤ A * (1 / firstRate g * dist x b) := by
      rw [integral_const_mul,integral_mul_const]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (exp_integral_le hy.1 (firstRate_pos hp.geometry)) dist_nonneg) hA
    _ = _ := by unfold A Bounds.τ; ring

namespace Bounds

theorem rest_cost (hp : Model P) : running P 0 0 = P.β/2*(Z₀ P)^2 := by
  rw [hp.running_eq,map_zero,zero_sub,norm_neg,target_norm,norm_zero]
  ring

theorem deleted_cost (hp : Model P) (hz : Heat P T x (fun _ => 0) z) (hx : ‖x‖ ≤ D)
    (hD : D ≤ S) (hS : Z₀ P ≤ S) :
    cost P T (fun _ => 0) z ≤ T * running P 0 0 + 2 * P.β * τ g * S * D := by
  have h := sharp_replay hp ((Steady.zero hp).heat hp.geometry hz.1) hz (S := 0)
    (fun _ _ => (norm_zero).le) ((dist_zero_left _).le.trans hx)
  rw [cost_constant _ _ _ hz.1,dist_zero_left,zero_add,abs_sub_comm,target_norm] at h
  apply sub_le_iff_le_add'.mp
  apply ((le_abs_self _).trans h).trans
  have hd := (norm_nonneg _).trans hx
  have hu := τ_pos hp.geometry
  have hb := hp.beta_pos
  calc
    _ ≤ P.β * τ g * (2*S) * D := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith only [hD,hS]) (by positivity))
      hx (norm_nonneg _) (by have := hd.trans hD; positivity)
    _ = _ := by ring

theorem cut_surcharge (hp : Model P) (hy : Heat P T x u y)
    (hs : StateBound y T S) (hS : Z₀ P ≤ S) (ht : t ∈ Icc 0 T)
    (hd : D ≤ S) (hx : ‖b‖ ≤ D) (ht' : t = T ∨ ‖y t‖ ≤ D) :
    value P (T-t) b ≤ action P u y t T + 8 * P.β * τ g * S * D := by
  have hD := (norm_nonneg _).trans hx
  have h₀ := hD.trans hd
  have hβ := hp.beta_pos
  have hτ := τ_pos hp.geometry
  rcases ht' with rfl | hyt
  · simp only [sub_self,value_zero_time,action,dt_same,integral_zero_measure,zero_add]
    positivity
  have h := hy.part hp.geometry ht.1 ht.2 le_rfl
  obtain ⟨w,hw,_⟩ := hp.heat_exists h.1 b h.2.1
  have he : dist (y t) b ≤ 2*D :=
    (dist_le_norm_add_norm _ _).trans (by linarith only [hx,hyt])
  have hr := sharp_replay hp h hw (hs.part ht.1 ht.2 le_rfl) he
  rw [abs_sub_comm,part_cost,target_norm] at hr
  apply (hw.value_le hp).trans
  apply sub_le_iff_le_add'.mp
  apply ((le_abs_self _).trans hr).trans
  calc
    _ ≤ P.β * τ g * (4*S) * (2*D) := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith only [hd,hS]) (by positivity)) he
      dist_nonneg (by positivity)
    _ = _ := by ring

theorem deletion (hp : Model P) (ho : Optimal P T x u y)
    (hy : StateBound y T S) (hS : Z₀ P ≤ S)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hD : D ≤ S)
    (hys : ‖y s‖ ≤ D) (hyt : t = T ∨ ‖y t‖ ≤ D) :
    action P u y s t ≤ (t-s)*running P 0 0 + 10 * P.β * τ g * S * D := by
  obtain ⟨z,hz,_⟩ := hp.heat_exists (sub_nonneg.mpr hst) (y s) (u := fun _ => 0) MemLp.zero
  have hw := deleted_cost hp hz hys hD hS
  have hd : ‖z (t-s)‖ ≤ D := by
    have h := hz.nonexpansive ((Steady.zero hp).heat hp.geometry hz.1) hp
      (right_mem_Icc.mpr hz.1)
    simp only [dist_zero_right] at h
    exact h.trans hys
  have hc := cut_surcharge hp ho.1 hy hS ⟨hs.trans hst,ht⟩ hD hd hyt
  have hj := hz.join_value hp (sub_nonneg.mpr ht)
  rw [show t-s+(T-t) = T-s by ring] at hj
  have hi := ho.split_value hp ⟨hs,hst.trans ht⟩
  rw [← ho.cost_eq] at hi
  have ha : cost P s u y + action P u y s t = cost P t u y :=
    ho.1.action_add hp le_rfl hs hst ht
  have hb : cost P t u y + action P u y t T = cost P T u y :=
    ho.1.action_add hp le_rfl (hs.trans hst) ht le_rfl
  linarith only [hw,hc,hj,hi,ha,hb]

end Bounds

end HeatRigidity
