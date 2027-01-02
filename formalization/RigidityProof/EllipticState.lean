module

public import RigidityProof.EllipticField
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
## Smooth parametrization by arbitrary steady inputs
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

theorem local_diffeo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {f : E → F} {x : E} {A : E ≃L[ℝ] F} (hf : ContDiffAt ℝ 2 f x)
    (ha : HasFDerivAt f (A : E →L[ℝ] F) x) :
    ∃ h : F → E, ContDiffAt ℝ 2 h (f x) ∧ h (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (h y) = y) ∧ (∀ᶠ y in 𝓝 x, h (f y) = y) := by
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let e := hf.toOpenPartialHomeomorph f ha hn
  refine ⟨hf.localInverse ha hn,hf.to_localInverse ha hn,hf.localInverse_apply_image ha hn,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds
      (hf.image_mem_toOpenPartialHomeomorph_target ha hn)] with y hy using e.right_inv hy
  filter_upwards [e.open_source.mem_nhds
    (hf.mem_toOpenPartialHomeomorph_source ha hn)] with y hy using e.left_inv hy

theorem local_diffeo_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {A : E →L[ℝ] E} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (ha : HasFDerivAt f A x) (hu : IsUnit A) :
    ∃ h : E → E, ContDiffAt ℝ 2 h (f x) ∧ h (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (h y) = y) ∧ (∀ᶠ y in 𝓝 x, h (f y) = y) := by
  obtain ⟨u,rfl⟩ := hu
  exact local_diffeo (A := ContinuousLinearEquiv.ofUnit u) hf ha

namespace Elliptic

def load (hp : Model P) (v : U g) := Classical.epsilon fun x => field hp x = inject hp.geometry v

theorem field_load (hp : Model P) (v : U g) : field hp (load hp v) = inject hp.geometry v := by
  obtain ⟨a,ha,_⟩ := hp.steady_exists v
  obtain ⟨h,F,hd,hf,he⟩ := (steady_iff_drift hp.geometry).mp ha
  have hi := field_drift hp (-h)
  rw [hd.inverse hp.geometry] at hi
  have eq : field hp (-h) = inject hp.geometry v := by
    obtain ⟨l,J,hl,hj,hj'⟩ := hi
    have hj'' : J = F := Lp.ext (by filter_upwards [hj,hf] with ξ h₁ h₂ using h₁.trans h₂.symm)
    rw [hj',hl.unique hd,hj'',he]
  exact Classical.epsilon_spec (show ∃ x, field hp x = inject hp.geometry v from ⟨_,eq⟩)

def state (hp : Model P) (v : U g) := poisson hp.geometry (load hp v)

theorem steady (hp : Model P) (v : U g) : Steady P (state hp v) v := by
  rw [steady_iff_drift hp.geometry,← field_load]
  exact field_drift hp _

theorem state_eq (hp : Model P) {a : H g} {v : U g} (ha : Steady P a v) :
    state hp v = a := (steady hp v).state_unique ha hp

theorem load_smooth (hp : Model P) : ContDiff ℝ 2 (load hp) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  obtain ⟨f,hf,_,he,_⟩ := local_diffeo_unit (field_smooth hp).contDiffAt
    (field_deriv hp (load hp v)) (slope_unit hp _)
  rw [field_load hp] at hf he
  refine (hf.comp v (inject hp.geometry).contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [((inject hp.geometry).continuous.tendsto v).eventually he] with w hw
  exact field_injective hp ((field_load hp w).trans hw.symm)

theorem state_smooth (hp : Model P) : ContDiff ℝ 2 (state hp) :=
  (poisson hp.geometry).contDiff.comp (load_smooth hp)

theorem state_injective (hp : Model P) : Function.Injective (state hp) := by
  intro u v he
  have hh := steady hp u
  rw [he] at hh
  exact hh.input_unique (steady hp v) hp.geometry

end Elliptic

end HeatRigidity
