module

public import RigidityProof.SteadySizes
public import RigidityProof.FirstRate

/-!
## Names for the intermediate quantities in the frozen definition of scales

These names make the estimates usable without repeatedly expanding the nested
formulae. The concluding equation is by reduction. See tools/bounds_names.py.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ENNReal Topology

set_option autoImplicit false

namespace HeatRigidity.Bounds
variable {g : Geometry}

def lam (g : Geometry) :=
  firstRate g

def vΩ (g : Geometry) :=
  Real.sqrt ((dx g).real univ)

def vω (g : Geometry) :=
  Real.sqrt ((du g).real univ)

def Z₀ (P : Problem g) :=
  Real.sqrt (∫ ξ, P.z ξ ^ 2 ∂dz g)

def H₀ (g : Geometry) :=
  ∫ t in Ioi (0 : ℝ), kernelBound g t

def Kd (P : Problem g) :=
  32 * (1 + P.β) * (1 + (Z₀ P) ^ 2) * (1 + 1 / (lam g)) ^ 2

def Ld (P : Problem g) :=
  2 + 8 * (Kd P) / (lam g)

def Cd (P : Problem g) :=
  2 * (Kd P) * (1 + 3 * (Ld P))

def Ce (P : Problem g) :=
  2 * (Cd P) / (1 - Real.exp (-(lam g)))

def Cf (P : Problem g) :=
  1 + (Ce P) / (lam g)

def K₀ (P : Problem g) :=
  (Cd P) + (Cf P) + 1 / (lam g) + (1 + 1 / (lam g) ^ 2) * (Kd P) * (1 + (Ce P))

def Y (P : Problem g) :=
  fun r : ℝ => Real.sqrt ((K₀ P) * (1 + (max 1 (vΩ g)) ^ 2 * r ^ 2))

def U₀ (P : Problem g) :=
  fun r : ℝ => (vω g) * P.β * (H₀ g) * ((Y P) r + (Z₀ P))

def rM (P : Problem g) :=
  sSup (steadySizes P)

def r (P : Problem g) :=
  (rM P) + Real.sqrt (2 * (K₀ P))

def F₀ (P : Problem g) :=
  (r P) + kernelBound g (1 / 2) * (Y P) (r P) + (H₀ g) * (U₀ P) (r P)

def J₀ (P : Problem g) :=
  (U₀ P) (r P) + (vΩ g) * sSup ((fun s => |P.f s|) '' Icc (-(F₀ P)) (F₀ P))

def Pr (P : Problem g) :=
  1 + (F₀ P) + (U₀ P) (r P) + (r P) + 2 * (Y P) (r P) + 2 * (J₀ P)

def cap (P : Problem g) :=
  1 + (rM P) + (Pr P)

def Pm (P : Problem g) :=
  sSup (adjointSizes P)

def Yc (P : Problem g) :=
  (1 + (H₀ g)) * (cap P)

def Pc (P : Problem g) :=
  (Pm P) + P.β * (H₀ g) * ((vΩ g) * (cap P) + (Z₀ P))

def D (P : Problem g) :=
  P.β + (Pc P) * sSup ((fun s => |deriv (deriv P.f) s|) '' Icc (-(Yc P)) (Yc P))

def d₀ (P : Problem g) :=
  (D P) / (lam g)

def Cs (P : Problem g) :=
  2 * (1 + (d₀ P)) * Real.exp (2 * (d₀ P))

def Cu (P : Problem g) :=
  6 * (Cs P)

def Cv (P : Problem g) :=
  (Cs P) + 2 * (Cu P)

def μ₀ (g : Geometry) :=
  min 1 ((lam g) / 2)

def Cw (P : Problem g) :=
  3 * ((Pm P) ^ 2 + ((D P) * (Cv P) / (lam g)) ^ 2 * (1 + Real.exp (μ₀ g) / (1 - Real.exp (-(lam g)))))

def L (P : Problem g) :=
  1 + 2 * (vΩ g) * (cap P) + (Pm P) + (D P) + (Cu P) + (Cw P) + (D P) / (4 * (lam g))

def B (P : Problem g) :=
  8 * (1 + (L P)) ^ 3

def α₀ (P : Problem g) :=
  min ((μ₀ g) / 2) (1 / (2 * (B P) * (1 + 2 / (μ₀ g))))

def Ky (P : Problem g) :=
  4 * (L P) * Real.sqrt (2 * (B P)) / (α₀ P)

def a (P : Problem g) :=
  (α₀ P) / 2

def A (P : Problem g) :=
  (L P) * (1 + 2 * (Ky P) / (lam g))

def delay (g : Geometry) :=
  fun R : ℝ => 2 + (dx g).real univ * R ^ 2

theorem scales_eq (P : Problem g) :
    scales P = ⟨(cap P), (a P), (A P), fun R => Real.exp ((a P) * ((delay g) R + 1)) * ((A P) + (U₀ P) R + (L P))⟩ := rfl

end HeatRigidity.Bounds
