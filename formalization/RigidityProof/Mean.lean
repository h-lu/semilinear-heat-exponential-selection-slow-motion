module

public import RigidityProof.Samples

/-!
## Equality of the optimal mean and the stationary minimum (§5.1)

The earlier exclusion estimate for ρ < m holds on every sufficiently long
subinterval. Apply it to a fixed finite block of late integer windows, using
one optimizer throughout. The start may vary and need only stay bounded.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {η R K T : ℝ} {x : H g} {u : Input g} {y : Path g}

theorem outside_window (hp : Model P) (hy : Heat P T x u y)
    (hη : 0 < η) {n : ℕ} (hn : (n:ℝ) + 1 ≤ T) :
    η * outside (wells P) η n (n+1) y ≤ window P y n := by
  have hi := (dist_memLp P (hy.2.2.1.mono (Icc_subset_Icc (Nat.cast_nonneg n) hn))).integrable
    (by norm_num)
  rw [outside_meas]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hη.le)
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => Metric.infDist_nonneg) hi η)
  exact fun _ ht => (Metric.le_infDist hp.wells_nonempty).mpr ht

theorem block_outside (hp : Model P) (hy : Heat P T x u y)
    (hη : 0 < η) {d : ℝ} (n k : ℕ) (hn : ((n+k:ℕ):ℝ) ≤ T)
    (hw : ∀ i : ℕ, n ≤ i → i < n+k → window P y i ≤ d) :
    η * outside (wells P) η n (n+k:ℕ) y ≤ (k:ℝ) * d := by
  induction k with
  | zero =>
    simpa using mul_nonpos_of_nonneg_of_nonpos hη.le
      ((outside_le (wells P) η y (le_refl (n:ℝ))).trans_eq (sub_self _))
  | succ k ih =>
    have he : ((n+k.succ:ℕ):ℝ) = ((n+k:ℕ):ℝ) + 1 := by push_cast; ring
    rw [he] at hn ⊢
    have hs : (n:ℝ) ≤ ((n+k:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have ht : ((n+k:ℕ):ℝ) ≤ ((n+k:ℕ):ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    rw [← outside_add (wells P) η y hs ht,mul_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (ht.trans hn) fun i hi hj => hw i hi (by omega))
      ((outside_window hp hy hη hn).trans (hw _ (by omega) (by omega)))

theorem sample_mean (hp : Model P) (hR : 0 < R) (h : ∀ j, sample P R K x j) :
    rho P = m P := by
  by_contra hne
  obtain ⟨η,c,L,hη,hc,hL,H⟩ := hp.away (hp.rho_le_m.lt_of_ne hne) (R*‖ones g‖) 0
    (by positivity) le_rfl
  have hl : Tendsto (fun n : ℕ => (1+(n:ℝ)) ^ power P) atTop atTop :=
    (tendsto_pow_atTop (power_pos P).ne').comp
      (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((hl.const_div_atTop K).eventually_lt_const (half_pos (mul_pos hη hc)))
  obtain ⟨k,hk⟩ := exists_nat_gt L
  obtain ⟨z,hz,_,T,hT,u,y,hy,hw⟩ := h (n+k)
  have ht : ((n+k:ℕ):ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) (n+k)]
  have hs : (n:ℝ) ≤ ((n+k:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right _ _
  have hi := H T z u y (BoundedBy.norm_le hz) hy.1 (by rw [hy.cost_eq,sub_self])
    n (n+k:ℕ) (Nat.cast_nonneg _) hs ht (by push_cast; linarith)
  have hu := block_outside hp hy.1 hη n k ht (d := η*c/2)
    (fun i hi hj => (hw i hj.le).trans (hn i hi).le)
  have he := (mul_le_mul_of_nonneg_left hi hη.le).trans hu
  rw [Nat.cast_add] at he
  linarith only [he,mul_pos (mul_pos hη hc) (hL.trans hk)]

theorem samples_mean (hp : Model P) (h : richSamples P) : rho P = m P := by
  obtain ⟨_,_,hh⟩ := h 1 one_pos
  exact sample_mean hp one_pos (hh 0 (zero_start g zero_le_one))

theorem initial_mean (hp : Model P) (h : initialObservation P) : rho P = m P :=
  samples_mean hp (initial_samples h)

variable {W : H g → ℝ}

theorem value_tendsto (hm : rho P = m P) (hw : ValueLimit P W) (x : H g) :
    Tendsto (excessValue P x) atTop (𝓝 (W x)) := by
  unfold excessValue
  simpa only [reduced,hm] using hw.point x

theorem value_glb (hp : Model P) (hm : rho P = m P) (hw : ValueLimit P W)
    (hx : x ∈ wells P) : IsGLB (excessValue P x '' Ioi 0) (W x) := by
  constructor
  · rintro _ ⟨T,hT,rfl⟩
    rw [excessValue,← hm,← EReal.coe_le_coe_iff,← hw.exit hp (hp.wells_subset_critical hm hx)]
    exact sInf_le ⟨T,le_of_lt hT,rfl⟩
  intro z hz
  apply ge_of_tendsto (value_tendsto hm hw x)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using hz ⟨t,ht,rfl⟩

theorem initial_value (hp : Model P) (hi : initialObservation P) :
    ∃ W : H g → ℝ, ValueLimit P W ∧ (∀ x, Tendsto (excessValue P x) atTop (𝓝 (W x))) ∧
      (∀ x ∈ wells P, IsGLB (excessValue P x '' Ioi 0) (W x)) := by
  obtain ⟨W,hw⟩ := hp.has_correction
  have hm := initial_mean hp hi
  exact ⟨W,hw,value_tendsto hm hw,fun _ hx => value_glb hp hm hw hx⟩

end HeatRigidity
