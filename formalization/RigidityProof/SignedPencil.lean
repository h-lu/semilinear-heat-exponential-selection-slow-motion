module

public import RigidityProof.GoodLine

/-!
## Signs and norms for the old real pencil and the complex Hamiltonian
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

open Switch Switch.Spectral

namespace Axis

variable {b r : H g} {J : Linearized P b r} {hg : Allowed g} {σ ν C : ℝ} {F X : Modes g}

def signed (X : Modes g) : CPair g := pack (X.1.1,-X.2.1) (X.1.2,-X.2.2)
def data (F : Modes g) : CPair g := pack (-F.1.1,-F.2.1) (-F.1.2,-F.2.2)

theorem mode_graph {x y p q f j : H g}
    (ha : Dirichlet x (J.Q x-ν • y-(f-(σ • x+feedbackMap hg p))))
    (hb : Dirichlet p (J.Q p+ν • q-(j-(-σ • p-J.M x)))) :
    Graph (frame hg J) (x,-p) ((-f,-j)+(σ • (x,-p)-ν • (y,-q))) := by
  have he : Dirichlet (-p) (-(J.Q p+ν • q-(j-(-σ • p-J.M x)))) := by
    simpa only [neg_one_smul] using hb.smul (-1)
  simp only [Graph,frame,blocks_apply,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,map_neg,smul_neg,neg_smul,Switch.inside,feedbackMap] at *
  constructor
  · convert ha using 1; abel
  convert he using 1; abel

theorem pencil_shift (h : Pencil hg J σ ν F X) :
    Shifted (frame hg J) ((σ:ℂ)+point ν) (signed X) (data F) := by
  simp only [Pencil,HeatSelection.diagonal,Harmonic,coupling,Prod.fst_sub,Prod.snd_sub,neg_smul,
    sub_neg_eq_add,← sub_eq_add_neg] at h
  have h₁ := mode_graph (ν := ν) (σ := σ) (hg := hg) (J := J) (x := X.1.1)
    (p := X.2.1) (y := X.1.2) (q := X.2.2) (f := F.1.1) (j := F.2.1)
    (by simpa only [neg_smul] using h.1.1) (by simpa only [neg_smul] using h.2.1)
  have h₂ := mode_graph (ν := -ν) (σ := σ) (hg := hg) (J := J) (x := X.1.2)
    (p := X.2.2) (y := X.1.1) (q := X.2.1) (f := F.1.2) (j := F.2.2)
    (by simpa only [neg_smul,sub_neg_eq_add] using h.1.2)
    (by simpa only [neg_smul,← sub_eq_add_neg] using h.2.2)
  simp only [Shifted,signed,data,map_add,real_smul,imag_smul,real_pack,imag_pack,point,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,one_mul,zero_add,add_zero,sub_zero]
  rw [neg_smul,sub_neg_eq_add] at h₂
  exact ⟨h₁,h₂⟩

theorem signed_sq (X : Modes g) : modeSq X ≤ 2 * ‖signed X‖^2 := by
  have h₁ : ‖(signed X).1‖ ≤ ‖signed X‖ := le_max_left ..
  have h₂ : ‖(signed X).2‖ ≤ ‖signed X‖ := le_max_right ..
  have hi := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  rw [← two_mul] at hi
  simpa only [modeSq,signed,pack,combine_norm,norm_neg] using hi

theorem data_sq (F : Modes g) : ‖data F‖^2 ≤ modeSq F := by
  rw [Prod.norm_def]
  rcases le_total ‖(data F).1‖ ‖(data F).2‖ with h|h
  · rw [max_eq_right h]
    simp only [data,pack,combine_norm,norm_neg,modeSq]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  simp only [data,pack,combine_norm,norm_neg,modeSq]
  exact le_add_of_nonneg_right (by positivity)

end Axis

end HeatRigidity
