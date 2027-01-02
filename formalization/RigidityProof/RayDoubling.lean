module

public import RigidityProof.RayAmplitude

/-!
## Closing the amplitude bound without any a priori Lipschitz estimate
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral Axis

namespace Hamilton

variable {W : H g → ℝ} {A B S R L a d K s t : ℝ} {x y b c : H g} {hp : Model P}
  {X Y Z : ℝ → E g}

/-- A common spatial bound large enough to include a ray from each of the
perturbed initial states. -/
def room (hp : Model P) (W : H g → ℝ) (S : ℝ) : Prop :=
  ∀ x, BoundedBy x (|stateRadius P|+1) → ∃ X, Ray hp W S x X

theorem room_exists (hp : Model P) (hw : ValueLimit P W) (S : ℝ) :
    ∃ R : ℝ, S ≤ R ∧ 0 ≤ R ∧ room hp W R := by
  obtain ⟨R,_,hR,hr⟩ := ray_exists hp hw (by positivity : 0 ≤ |stateRadius P|+1)
  refine ⟨max S R,le_max_left ..,hR.trans (le_max_right ..),fun x hx => ?_⟩
  obtain ⟨X,h,_⟩ := hr x hx
  exact ⟨_,h.enlarge (le_max_right ..)⟩

theorem Ray.fits_start (h : Ray hp W S x X) (hh : fits b X a) :
    BoundedBy (x-b) a ∧ ‖x-b‖ ≤ a := by
  rw [← h.initial]
  exact ⟨hh.2,hh.1 0 le_rfl⟩

theorem double_ray (hp : Model P) (hw : ValueLimit P W) (hm : rho P = m P)
    (h : rayPower hp W) (hS : 0 ≤ S) (hr : room hp W S) :
    ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ {X : ℝ → E g} {x b : H g} {d a : ℝ},
      Ray hp W S x X → b ∈ wells P → 0 < d → d^trackDegree P = a → a ≤ α → fits b X a →
      K*d ≤ 1 ∧ ∃ y Y, Ray hp W S y Y ∧ fits b Y ((2+K*d)*a) ∧
        ∀ t : ℝ, 0 ≤ t → ‖discrepancy b X Y t‖ ≤ K*d*a := by
  obtain ⟨δ,K,hδ,hK,he⟩ := double_estimate hp hm h hS
  let r := min δ K⁻¹
  have hr' : 0 < r := by unfold r; positivity
  let D := r^trackDegree P
  have hD : 0 < D := pow_pos hr' _
  have hstep {a d : ℝ} (hd : 0 < d) (ha : d^trackDegree P = a) (hi : a ≤ D) :
      d ≤ δ ∧ K*d ≤ 1 := by
    have hj := (pow_le_pow_iff_left₀ hd.le hr'.le (degree_pos P).ne').mp (ha.trans_le hi)
    exact ⟨hj.trans (min_le_left ..),by
      simpa only [mul_inv_cancel₀ hK.ne'] using mul_le_mul_of_nonneg_left
        (hj.trans (min_le_right ..)) hK.le⟩
  obtain ⟨η,hη,hn⟩ := ray_near hp hw hm h hS hD
  refine ⟨min D (min (1/2) (η/2)),K,by positivity,hK,?_⟩
  intro X x b d a hx hb hd ha hi hh
  have ha' : 0 < a := ha ▸ by positivity
  obtain ⟨h₁,h₂⟩ := hstep hd ha ((le_min_iff.mp hi).1)
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp (le_min_iff.mp hi).2
  let y := b + (2:ℝ) • (x-b)
  have hy : y-b = (2:ℝ) • (x-b) := add_sub_cancel_left .. 
  obtain ⟨hs,ht⟩ := hx.fits_start hh
  obtain ⟨Y,hY⟩ := hr y (perturb_bound hp hb hs h₃)
  have hinit : BoundedBy ((Y 0).1-b) (2*a) := by rw [hY.initial,hy]; exact twice_bound hs
  have h₀ := hn hb hY (by
    rw [hy,norm_smul,Real.norm_of_nonneg zero_le_two]; linarith only [ht,h₄])
  have hv : covers b Y D := fun t ht =>
    (show ‖(Y t).1-b‖ ≤ ‖Y t-label P b‖ from le_max_left ..).trans (h₀ _ ht)
  have hj : amplitude b Y ≤ 4*a := by
    by_contra! hu
    let c := amplitude b Y/4
    have hc : a < c := by unfold c; linarith
    obtain ⟨e,hp',hc'⟩ := amp_root P (ha'.trans hc)
    have h₅ : c ≤ D := by unfold c; linarith only [hv.upper,hD]
    obtain ⟨h₆,h₇⟩ := hstep hp' hc' h₅
    have hfit : fits b Y (4*c) := by
      rw [show 4*c = amplitude b Y by unfold c; ring]
      exact ⟨hv.at_amplitude,hinit.mono (by linarith)⟩
    have herr := he hx hY hb hp' h₆ hc' (hh.mono hc.le) hfit hy
    have hm' := (amplitude_double hh.1 herr).upper
    have hu' := mul_le_of_le_one_left (ha'.trans hc).le h₇
    unfold c at hm' hu'
    linarith only [hu,hm',hu',ha']
  have herr := he hx hY hb hd h₁ ha hh
    ⟨fun t ht => (hv.at_amplitude t ht).trans hj,hinit.mono (by linarith)⟩ hy
  refine ⟨h₂,y,Y,hY,⟨?_,?_⟩,herr⟩
  · rw [add_mul]; exact amplitude_double hh.1 herr
  rw [add_mul]
  exact hinit.mono (le_add_of_nonneg_right (by positivity))

end Hamilton

end HeatRigidity
