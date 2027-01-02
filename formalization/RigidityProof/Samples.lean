module

public import RigidityProof.Observations

/-!
## Finite lists of observations with varying initial states (§§5 and 11)

The tolerance is spatial in H. For a fixed index j the j+1 time inequalities
are simultaneous and the optimizer is common. No diagonal change of a fixed
window within an optimizer is allowed.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Metric Interpolation

/-- Data available at one spatial resolution and one finite list of windows. -/
def sample (P : Problem g) (R K : ℝ) (x : H g) (j : ℕ) : Prop :=
  ∃ x' ∈ initialBall g R, dist x' x < mesh j ∧
    ∃ T : ℝ, 2 * (j:ℝ) + 2 ≤ T ∧ ∃ u y, Optimal P T x' u y ∧
      ∀ l : ℕ, l ≤ j → window P y l ≤ K / (1 + (l:ℝ)) ^ power P

def richSamples (P : Problem g) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧ ∀ x ∈ initialBall g R, ∀ j, sample P R K x j

theorem initial_samples (hi : initialObservation P) : richSamples P := by
  intro R hR
  obtain ⟨K,D,hD,hd,hw⟩ := hi R hR
  refine ⟨|K| + 1,by positivity,fun x hx j => ?_⟩
  obtain ⟨z,hz,h⟩ := Metric.mem_closure_iff.mp (hd hx) _ (mesh_pos j)
  obtain ⟨T,u,y,hopt,hwin⟩ := hw z hz
  have ha : ∀ᶠ i in atTop, ∀ l ∈ Iic j,
      window P (y i) l ≤ (|K| + 1) / (1 + (l:ℝ)) ^ power P := by
    apply (finite_Iic j).eventually_all.mpr
    intro l _
    filter_upwards [hwin l (1 / (1 + (l:ℝ)) ^ power P) (by positivity)] with i hi
    rw [add_div]
    exact hi.2.trans (add_le_add
      (div_le_div_of_nonneg_right (le_abs_self K) (by positivity)) le_rfl)
  obtain ⟨i,ht,hl⟩ := ((hopt.1.eventually (eventually_ge_atTop (2*(j:ℝ)+2))).and ha).exists
  exact ⟨z,hD hz,by rwa [dist_comm],T i,ht,u i,y i,(hopt.2 i).2,hl⟩

theorem samples_obstruction (hf : ¬richSamples P) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K →
      ∃ (O : Set (H g)) (l₀ : ℕ) (T₀ : ℝ),
        IsOpen O ∧ (initialBall g R ∩ O).Nonempty ∧ (l₀ : ℝ) + 1 < T₀ ∧
        ∀ x ∈ initialBall g R ∩ O, ∀ T : ℝ, T₀ ≤ T → ∀ u y, Optimal P T x u y →
          ∃ l : ℕ, l ≤ l₀ ∧ K < (1 + (l : ℝ)) ^ power P * window P y l := by
  unfold richSamples at hf
  push Not at hf
  obtain ⟨R,hR,h⟩ := hf
  refine ⟨R,hR,fun K hK => ?_⟩
  obtain ⟨x,hx,j,hj⟩ := h K hK
  refine ⟨ball x (mesh j),j,2*(j:ℝ)+2,isOpen_ball,
    ⟨x,hx,mem_ball_self (mesh_pos j)⟩,by linarith [Nat.cast_nonneg (α := ℝ) j],?_⟩
  rintro z ⟨hz,hd⟩ T ht u y hy
  by_contra! hn
  apply hj
  exact ⟨z,hz,hd,T,ht,u,y,hy,fun l hl =>
    (le_div_iff₀' (by positivity)).mpr (hn l hl)⟩

variable {R K : ℝ} {x : H g}

theorem sample_sequence (h : ∀ j, sample P R K x j) :
    ∃ (X : ℕ → H g) (T : ℕ → ℝ) (u : ℕ → Input g) (y : ℕ → Path g),
      Tendsto X atTop (𝓝 x) ∧ Tendsto T atTop atTop ∧
      ∀ j, X j ∈ initialBall g R ∧ 2 * (j:ℝ) + 2 ≤ T j ∧ Optimal P (T j) (X j) (u j) (y j) ∧
      ∀ l : ℕ, l ≤ j → window P (y j) l ≤ K / (1 + (l:ℝ)) ^ power P := by
  choose X hX hd T hT u y hy hw using h
  refine ⟨X,T,u,y,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (hd j).le) mesh_tendsto),
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop,
    fun j => ⟨hX j,hT j,hy j,hw j⟩⟩
  intro j
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hT j)

theorem zero_start (g : Geometry) (hR : 0 ≤ R) : (0:H g) ∈ initialBall g R := by
  change BoundedBy (0 : H g) R
  filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ he
  simpa only [he,Pi.zero_apply,abs_zero] using hR

end HeatRigidity
