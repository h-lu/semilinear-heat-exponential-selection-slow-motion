module

public import RigidityProof.StationaryDerivative
public import RigidityProof.Periodic

/-!
## Local quadratic growth in the unrestricted control Hilbert space
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

namespace Elliptic
variable {k : ℕ} {φ : H g → ℝ} {u : U g}

theorem state_dirichlet (hp : Model P) (v : U g) :
    Dirichlet (state hp v) (lap (state hp v)) := by
  have hd : Dirichlet (state hp v) (-load hp v) := poisson_spec hp.geometry _
  rwa [lap_eq hd]

theorem load_cont (hp : Model P) : Continuous (lap ∘ state hp) := by
  have he : lap ∘ state hp = fun v => -(load hp v) := funext fun _ =>
    lap_eq (poisson_spec hp.geometry _)
  rw [he]
  exact (load_smooth hp).continuous.neg

def size (hp : Model P) (u : U g) :=
  energyLength (state hp u) + ‖spatial (state hp u)‖ + ‖u‖

theorem size_cont (hp : Model P) : Continuous (size hp) := by
  have hc := (state_smooth hp).continuous
  have hs := continuousOn_univ.mp (spatial_cont_graph hp.geometry
    (hc.continuousOn (s := univ)) (load_cont hp).continuousOn (fun _ _ => state_dirichlet hp _))
  exact (((hc.inner (𝕜 := ℝ) (load_cont hp)).neg.sqrt).add hs.norm).add continuous_id.norm

theorem local_cap (hp : Model P) (hu : objective hp u = m P) :
    ∀ᶠ v in 𝓝 u, inCap P (state hp v) ∧ ‖v‖ ≤ (scales P).cap := by
  have ho := (minimizes_iff hp u).mp hu
  have hb := mem_wells_iff.mpr ⟨_,ho⟩
  have he : size hp u ∈ steadySizes P := by
    rw [steadySizes_eq hp]
    exact ⟨_,hb,by dsimp only; rw [steadyInput_eq hp ho]; rfl⟩
  have hi : size hp u < (scales P).cap := by
    apply lt_of_lt_of_le _ (Bounds.cap_ge hp)
    linarith only [(steadySizes_max hp).2 he]
  filter_upwards [((size_cont hp).tendsto u).eventually_lt_const hi] with v hv
  obtain ⟨G,D,hG,_⟩ := state_dirichlet hp v
  have ha := mem_top ((state_dirichlet hp v).bounded hp.geometry)
  unfold size at hv
  rw [← length_eq hG (state_dirichlet hp v),spatial_norm ha] at hv
  have hh : 0 ≤ gradientLength G := Real.sqrt_nonneg _
  exact ⟨⟨G,hG,(supSize_bound ha).mono (by linarith only [hv,norm_nonneg v])⟩,
    by linarith only [hv,hh,supSize_nonneg (state hp v)]⟩

theorem local_growth (hp : Model P) (hk : 8 ≤ k) (hc : comparison P k φ)
    (hu : objective hp u = m P) :
    ∀ᶠ v in 𝓝 u, ∃ w, objective hp w = m P ∧
      ‖v-w‖^2 ≤ k * (objective hp v - m P) := by
  filter_upwards [local_cap hp hu] with v hv
  have hi := steady_growth hp hk hc (steady hp v) hv.1 hv.2
  rw [one_div,inv_mul_le_iff₀ (positive_index hk)] at hi
  let f := fun z : H g × U g => ‖state hp v - z.1‖^2 + ‖v-z.2‖^2
  obtain ⟨⟨x,w⟩,hw,he⟩ := hp.optima_compact.exists_isMinOn hp.optima_nonempty
    (show ContinuousOn f (optima P) by unfold f; fun_prop)
  have hl : ‖state hp v-x‖^2 + ‖v-w‖^2 ≤ pairDistSq P (state hp v) v :=
    le_csInf (hp.optima_nonempty.image f) (by rintro _ ⟨z,hz,rfl⟩; exact he hz)
  exact ⟨w,(minimizes_iff hp w).mpr (by rwa [state_eq hp hw.1]),
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hl.trans hi)⟩

end Elliptic

end HeatRigidity
