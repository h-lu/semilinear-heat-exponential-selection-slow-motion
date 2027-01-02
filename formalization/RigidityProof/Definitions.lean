module

public import HeatProof.HorizonContinuity

/-!
# Definitions for the proof of exponential selection and slow motion

Haibo Lu, paper e9c5cfae9ac5b48c4c85e6aa3e5810b670a5a6c8.
Using the unmodified HeatProof sources of 92e35d24af9a2e3039470322099f60d33ad74e6a.
The coordinate for the second component of Shift is the negative adjoint.
The interface uses the same elaborated declarations as the frozen challenge.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity

open HeatSelection

/- The standalone challenge elaborates H, HC, Model and these definitions in
one module. Lean reuses the nested proofs from those three declarations there.
The proof cache is local to a module, so select the same four proof constants
from the pinned HeatProof.Definitions here. The two numeral instances certify
2 and 3. The other two proofs give continuity of the additive group operations.
The local notations and inline letI bindings keep the original Lp operations
with exactly the same instance arguments. -/
attribute [local instance] HeatSelection.H._proof_2 HeatSelection.Model._proof_1

local notation "realAEEqGroup(" μ ")" =>
  @AEEqFun.instAddGroup _ ℝ _ μ (_) Real.normedAddCommGroup.toAddCommGroup.toAddGroup
    HeatSelection.H._proof_1

local notation "complexAEEqGroup(" μ ")" =>
  @AEEqFun.instAddGroup _ ℂ _ μ (_) Complex.instNormedAddCommGroup.toAddCommGroup.toAddGroup
    HeatSelection.HC._proof_1

variable {g : Geometry}

/-! ## Distances, powers and observations (§1) -/

/-- The closed spatial L∞ ball, viewed in the H metric. -/
def initialBall (g : Geometry) (R : ℝ) : Set (H g) := {x | BoundedBy x R}

/-- Squared Hilbert product distance to the graph S. Both terms use the same pair. -/
def pairDistSq (P : Problem g) (y : H g) (u : U g) : ℝ :=
  letI : Sub (H g) := @AddSubgroup.sub _ realAEEqGroup(dx g) (Lp ℝ 2 (dx g))
  letI : Sub (U g) := @AddSubgroup.sub _ realAEEqGroup(du g) (Lp ℝ 2 (du g))
  sInf ((fun a : H g × U g => ‖y - a.1‖ ^ 2 + ‖u - a.2‖ ^ 2) '' optima P)

/-- The integral 𝒟 of the squared pair distance on [s,t]. -/
def dissipation (P : Problem g) (y : Path g) (u : Input g) (s t : ℝ) : ℝ :=
  ∫ r, pairDistSq P (y r) (u r) ∂dt s t

/-- Membership in one generalized eigenspace on the imaginary axis. In the
coordinates (w,−q), Shift is conjugate to ℋ_b − iν. Every iterate up to
the last application must belong to the two Dirichlet domains. -/
def imaginaryRoot (P : Problem g) (b p : H g) (v : Phase g) : Prop :=
  letI : Zero (HC g) := @AddSubgroup.zero _ complexAEEqGroup(dx g) (Lp ℂ 2 (dx g))
  ∃ (ν : ℝ) (n : ℕ) (z : ℕ → Phase g), 0 < n ∧ z 0 = v ∧ z n = 0 ∧
    ∀ i < n, Shift P b p (Complex.I * (ν : ℂ)) (z i) (z (i+1))

/-- One and all independent family sizes at a single steady triple, allowing
different imaginary frequencies within the family. The maximum is N, including
algebraic multiplicities. Its finiteness is an obligation in the first target. -/
def counts (P : Problem g) : Set ℕ :=
  insert 1 {d | ∃ (b : H g) (a : U g) (p : H g), Triple P b a p ∧
    ∃ v : Fin d → Phase g, LinearIndependent ℂ v ∧ ∀ i, imaginaryRoot P b p (v i)}

/-- The exact sufficient exponent (1.6). -/
def power (P : Problem g) : ℕ := 4 * sSup (counts P) + 2

/-- The unsquared H-distance integrated on integer unit window l. -/
def window (P : Problem g) (y : Path g) (l : ℕ) : ℝ :=
  ∫ t, Metric.infDist (y t) (wells P) ∂dt (l : ℝ) ((l : ℝ) + 1)

/-- Real horizons tending to infinity with a global optimizer at each horizon. -/
def optimizing (P : Problem g) (x : H g) (T : ℕ → ℝ)
    (u : ℕ → Input g) (y : ℕ → Path g) : Prop :=
  Tendsto T atTop atTop ∧ ∀ j, 0 < T j ∧ Optimal P (T j) x (u j) (y j)

/-- Common quantifiers of Definition 1.1. The observation gets the entire
sequence chosen for x, after the constant and dense subset are fixed. -/
def observed (P : Problem g) (test : ℝ → (ℕ → ℝ) → (ℕ → Path g) → Prop) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ (K : ℝ) (D : Set (H g)),
    D ⊆ initialBall g R ∧ initialBall g R ⊆ closure D ∧
    ∀ x ∈ D, ∃ T u y, optimizing P x T u y ∧ test K T y

/-- (I), as eventual ε-inequalities for each fixed l on the same sequence.
The window is required to be inside the horizon only eventually. -/
def initialObservation (P : Problem g) : Prop :=
  observed P fun K T y =>
    ∀ l : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (l : ℝ) + 1 ≤ T j ∧ window P (y j) l ≤ K / (1 + (l : ℝ)) ^ power P + ε

/-- (S), all complete integer windows at each of the selected horizons. -/
def twoSidedObservation (P : Problem g) : Prop :=
  observed P fun K T y =>
    ∀ j (l : ℕ), (l : ℝ) + 1 ≤ T j →
      window P (y j) l ≤ K * (1 / (1 + (l : ℝ)) ^ power P + 1 / (T j - l) ^ power P)

/-- (1.10) for every global optimizer, with real T ≥ 1 and real depth h. -/
def depthBound (P : Problem g) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ x ∈ initialBall g R, ∀ T : ℝ, 1 ≤ T → ∀ u y, Optimal P T x u y →
      ∀ h ∈ Icc 0 (T / 2), dissipation P y u h (T - h) ≤ K * (Real.exp (-μ * h) + 1 / T)

/-! ## The two alternatives for a fixed start (§1) -/

/-- A boundaryless embedded finite-dimensional C² submanifold, in graph charts.
π is a continuous linear left coordinate on each translated parametrization.
The parameter neighborhood is open in the whole Euclidean space, also for d = 0. -/
def embedded (M : Set (H g)) : Prop :=
  letI : Sub (H g) := @AddSubgroup.sub _ realAEEqGroup(dx g) (Lp ℝ 2 (dx g))
  ∃ d : ℕ, ∀ x ∈ M,
    ∃ (O : Set (H g)) (V : Set (EuclideanSpace ℝ (Fin d)))
      (f : EuclideanSpace ℝ (Fin d) → H g) (π : H g →L[ℝ] EuclideanSpace ℝ (Fin d)),
      IsOpen O ∧ x ∈ O ∧ IsOpen V ∧ 0 ∈ V ∧ f 0 = x ∧ ContDiffOn ℝ 2 f V ∧
      (∀ v ∈ V, π (f v - x) = v) ∧ f '' V = M ∩ O

/-- Finitely many compact connected components, each with its own chart dimension. -/
def steadyGeometry (P : Problem g) : Prop :=
  let components := connectedComponentIn (wells P) '' wells P
  components.Finite ∧ ∀ C ∈ components, IsCompact C ∧ embedded C

/-- The real excess e_T(x), normalized by m, with no sign imposed. -/
def excessValue (P : Problem g) (x : H g) (T : ℝ) : ℝ := value P T x - m P * T

/-- All positive real horizons and all optimizers at one prescribed x. -/
def selected (P : Problem g) (x : H g) (K μ : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u y, Optimal P T x u y →
    ∃ b ∈ wells P, AtWell P T u y b K μ

/-- Theorem 1.3(1), including the absolute exponentially small error in the cost. -/
def fast (P : Problem g) (x : H g) (A : ℝ) : Prop :=
  (∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ selected P x K μ) ∧
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    |excessValue P x T - A| ≤ C * Real.exp (-c * T)

/-- The sum of three spatial essential suprema, using the continuous input
representative w. Infinite norms cannot satisfy a finite error bound. -/
def tripleError (y p : H g) :
    (w : Lp ℝ ∞ (du g)) → (b : H g) → (a : U g) → (q : H g) → ℝ≥0∞ :=
  -- Spell out the same L∞ subtype only in the lambda. Nested proofs are
  -- abstracted in the definition body, while the declaration type retains Lp.
  fun (w : Subtype (fun x => @Membership.mem _ _ (@SetLike.instMembership _ _
      (@AddSubgroup.instSetLike _ realAEEqGroup(du g))) (Lp ℝ ∞ (du g)) x)) b a q =>
    eLpNorm (fun ξ => y ξ - b ξ) ∞ (dx g) + eLpNorm (fun ξ => w ξ - a ξ) ∞ (du g) +
      eLpNorm (fun ξ => p ξ - q ξ) ∞ (dx g)

/-- A nonconstant path on one component, with distinct continuous endpoints.
No limit of the physical endpoint values is required. -/
def movingPath (P : Problem g) (Γ : Path g) : Prop :=
  ContinuousOn Γ (Icc 0 1) ∧ Γ 0 ∈ wells P ∧
  MapsTo Γ (Icc 0 1) (connectedComponentIn (wells P) (Γ 0)) ∧ Γ 0 ≠ Γ 1 ∧
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, Γ s ≠ Γ t

/-- Local uniform H convergence at rescaled times on the open unit interval. -/
def stateLimit (T : ℕ → ℝ) (y : ℕ → Path g) (Γ : Path g) : Prop :=
  Switch.Spectral.OnIntervals (Ioo 0 1) (fun j τ => y j (T j * τ)) Γ

/-- One sequence of actual adjoints and continuous representatives converges
with the states to the corresponding steady triples in spatial sup norm. -/
def tripleLimit (P : Problem g) (T : ℕ → ℝ) (u : ℕ → Input g)
    (y : ℕ → Path g) (Γ : Path g) : Prop :=
  ∃ (p : ℕ → Path g) (w : ℕ → Representative g) (a : Input g) (q : Path g),
    (∀ j, Adjoint P (T j) (y j) (p j) ∧ Represents (T j) (u j) (p j) (w j)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, Triple P (Γ τ) (a τ) (q τ)) ∧
    ∀ l r : ℝ, 0 < l → l ≤ r → r < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ τ ∈ Icc l r, let t := T j * τ
                     tripleError (y j t) (p j t) (w j t) (Γ τ) (a τ) (q τ) ≤ ENNReal.ofReal ε

/-- Theorem 1.3(2). Positive signed excess of order 1/T, and extraction
from every sequence on one common subsequence for the full triple. -/
def slow (P : Problem g) (x : H g) (A : ℝ) : Prop :=
  (∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop,
    c / T ≤ excessValue P x T - A ∧ excessValue P x T - A ≤ K / T) ∧
  ∀ T u y, optimizing P x T u y → ∃ (σ : ℕ → ℕ) (Γ : Path g), StrictMono σ ∧
    movingPath P Γ ∧ stateLimit (T ∘ σ) (y ∘ σ) Γ ∧
    tripleLimit P (T ∘ σ) (u ∘ σ) (y ∘ σ) Γ

/-- A is the limit as the real horizon tends to infinity. Exactly one branch holds. -/
def dichotomy (P : Problem g) (x : H g) (A : ℝ) : Prop :=
  Tendsto (excessValue P x) atTop (𝓝 A) ∧
    (fast P x A ∨ slow P x A) ∧ ¬(fast P x A ∧ slow P x A)

/-! ## The fixed constants in §§3, 9 and Appendix B

This implements the paper's explicit choice. None of the constants are
existential parameters of a test. In particular they do not depend on k.
-/

/-- Eigenvalues of the positive Dirichlet Laplacian. Dirichlet has sign Δ. -/
def dirichletRates (g : Geometry) : Set ℝ :=
  letI : Zero (H g) := @AddSubgroup.zero _ realAEEqGroup(dx g) (Lp ℝ 2 (dx g))
  {r | ∃ x : H g, x ≠ 0 ∧ Dirichlet x ((-r) • x)}

/-- First Dirichlet eigenvalue, as used in the heat kernel bound. -/
def firstRate (g : Geometry) : ℝ := sInf (dirichletRates g)

/-- The Euclidean gradient norm, not the Pi norm on a derivative tuple. -/
def gradientLength (G : Gradient g) : ℝ := Real.sqrt (∑ i, ‖G i‖ ^ 2)

/-- Spatial L∞ norm on the bounded steady states and adjoints in the maxima below. -/
def supSize (x : H g) : ℝ := (eLpNorm (⇑x) ∞ (dx g)).toReal

/-- Values whose maximum is r_M in the radius choice of §3.3. -/
def steadySizes (P : Problem g) : Set ℝ :=
  {r | ∃ (b : H g) (a : U g) (G : Gradient g), (b,a) ∈ optima P ∧ ZeroTrace b G ∧
    r = gradientLength G + supSize b + ‖a‖}

/-- Values whose maximum is P_m in Appendix B.2. -/
def adjointSizes (P : Problem g) : Set ℝ :=
  {r | ∃ b a p, Triple P b a p ∧ r = supSize p + ‖p‖ + ‖a‖}

/-- The integrable heat bound h₀ on positive times in Appendix B. -/
def kernelBound (g : Geometry) (t : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(g.n : ℝ) / 4) * Real.exp (-firstRate g * t / 2)

/-- The radius R_*, decay coefficient a_*, exit amplitude A_* and function R ↦ A_R. -/
structure Scales where
  cap : ℝ
  rate : ℝ
  exitAmp : ℝ
  entryAmp : ℝ → ℝ

/-- Appendix B.1 and B.2, followed by the common rates and amplitudes of §9.2.
The initial delay is 2 + |Ω| R². Z₀ is the L² norm of the target. -/
def scales (P : Problem g) : Scales :=
  let lam := firstRate g
  let vΩ := Real.sqrt ((dx g).real univ)
  let vω := Real.sqrt ((du g).real univ)
  let Z₀ := Real.sqrt (∫ ξ, P.z ξ ^ 2 ∂dz g)
  let H₀ := ∫ t in Ioi (0 : ℝ), kernelBound g t
  let Kd := 32 * (1 + P.β) * (1 + Z₀ ^ 2) * (1 + 1 / lam) ^ 2
  let Ld := 2 + 8 * Kd / lam
  let Cd := 2 * Kd * (1 + 3 * Ld)
  let Ce := 2 * Cd / (1 - Real.exp (-lam))
  let Cf := 1 + Ce / lam
  let K₀ := Cd + Cf + 1 / lam + (1 + 1 / lam ^ 2) * Kd * (1 + Ce)
  let Y := fun r : ℝ => Real.sqrt (K₀ * (1 + (max 1 vΩ) ^ 2 * r ^ 2))
  let U₀ := fun r : ℝ => vω * P.β * H₀ * (Y r + Z₀)
  let rM := sSup (steadySizes P)
  let r := rM + Real.sqrt (2 * K₀)
  let F₀ := r + kernelBound g (1 / 2) * Y r + H₀ * U₀ r
  let J₀ := U₀ r + vΩ * sSup ((fun s => |P.f s|) '' Icc (-F₀) F₀)
  let Pr := 1 + F₀ + U₀ r + r + 2 * Y r + 2 * J₀
  let cap := 1 + rM + Pr
  let Pm := sSup (adjointSizes P)
  let Yc := (1 + H₀) * cap
  let Pc := Pm + P.β * H₀ * (vΩ * cap + Z₀)
  let D := P.β + Pc * sSup ((fun s => |deriv (deriv P.f) s|) '' Icc (-Yc) Yc)
  let d₀ := D / lam
  let Cs := 2 * (1 + d₀) * Real.exp (2 * d₀)
  let Cu := 6 * Cs
  let Cv := Cs + 2 * Cu
  let μ₀ := min 1 (lam / 2)
  let Cw := 3 * (Pm ^ 2 + (D * Cv / lam) ^ 2 * (1 + Real.exp μ₀ / (1 - Real.exp (-lam))))
  let L := 1 + 2 * vΩ * cap + Pm + D + Cu + Cw + D / (4 * lam)
  let B := 8 * (1 + L) ^ 3
  let α₀ := min (μ₀ / 2) (1 / (2 * B * (1 + 2 / μ₀)))
  let Ky := 4 * L * Real.sqrt (2 * B) / α₀
  let a := α₀ / 2
  let A := L * (1 + 2 * Ky / lam)
  let delay := fun R : ℝ => 2 + (dx g).real univ * R ^ 2
  ⟨cap, a, A, fun R => Real.exp (a * (delay R + 1)) * (A + U₀ R + L)⟩

/-- The extrema, boundedness and signs underlying the explicit choice, recorded
as conclusions so that no comparison assumes an analytic estimate. -/
def scalesDefined (P : Problem g) : Prop :=
  IsLeast (dirichletRates g) (firstRate g) ∧ 0 < firstRate g ∧
  IntegrableOn (kernelBound g) (Ioi 0) ∧
  (∀ b ∈ wells P, ∃ a p, Triple P b a p ∧ MemLp (⇑b) ∞ (dx g) ∧ MemLp (⇑p) ∞ (dx g)) ∧
  IsGreatest (steadySizes P) (sSup (steadySizes P)) ∧
  IsGreatest (adjointSizes P) (sSup (adjointSizes P)) ∧
  1 ≤ (scales P).cap ∧ 0 < (scales P).rate ∧ (scales P).rate ≤ 1 ∧
  1 ≤ (scales P).exitAmp ∧ ∀ R : ℝ, 0 ≤ R → (scales P).exitAmp ≤ (scales P).entryAmp R

/-! ## The bounded comparison and the two constrained minima (§2) -/

/-- Membership in 𝒦_*. BoundedBy uses the remaining budget after the gradient. -/
def inCap (P : Problem g) (x : H g) : Prop :=
  ∃ G : Gradient g, ZeroTrace x G ∧ BoundedBy x ((scales P).cap - gradientLength G)

/-- The affine charge P_b^φ(x) at a label with adjoint p. -/
def charge (φ : H g → ℝ) (b p x : H g) : ℝ :=
  letI : Sub (H g) := @AddSubgroup.sub _ realAEEqGroup(dx g) (Lp ℝ 2 (dx g))
  φ b + ⟪p, x - b⟫_ℝ

/-- Definition 2.1. Only the start and the U-norm of the input are capped.
The two labels are independent and duration zero is included. -/
def comparison (P : Problem g) (k : ℕ) (φ : H g → ℝ) : Prop :=
  letI : Sub (H g) := @AddSubgroup.sub _ realAEEqGroup(dx g) (Lp ℝ 2 (dx g))
  ∀ b a p c d q, Triple P b a p → Triple P c d q →
  ∀ x, inCap P x → ∀ t ∈ Icc 0 (4 * (k : ℝ) ^ 2),
  ∀ u y, Heat P t x u y → (∀ᵐ r ∂dt 0 t, ‖u r‖ ≤ (scales P).cap) →
    2 / (k : ℝ) * dissipation P y u 0 t ≤
      cost P t u y - m P * t - charge φ b p x + charge φ c q (y t) +
      (k : ℝ) * (‖x - b‖ ^ 2 + ‖y t - c‖ ^ 2)

/-- The input is a steady input plus a time-L² increment constrained a.e. on D.
The absolute value in the exponential gives the opposite signs on the two ends. -/
def enveloped (P : Problem g) (k : ℕ) (A : ℝ) (D : Set ℝ) (b : H g) (u : Input g) : Prop :=
  letI : Add (U g) := @AddSubgroup.add _ realAEEqGroup(du g) (Lp ℝ 2 (du g))
  ∃ (a : U g) (v : Input g), (b,a) ∈ optima P ∧ MemLp v 2 (volume.restrict D) ∧
    ∀ᵐ t ∂volume.restrict D, u t = a + v t ∧
      ‖v t‖ ≤ A * (k : ℝ) ^ 3 * Real.exp (-(scales P).rate * |t| / (k : ℝ) ^ 2)

/-- On the past half-line the state must be bounded in H. The time-zero
endpoint is free. On every [-L,0] use the original positive-time heat graph. -/
def past (P : Problem g) (u : Input g) (y : Path g) : Prop :=
  (∃ C : ℝ, ∀ t : ℝ, t ≤ 0 → ‖y t‖ ≤ C) ∧
  ∀ L : ℝ, 0 ≤ L → Heat P L (y (-L)) (offset (-L) u) (offset (-L) y)

/-- On the future half-line only the prescribed initial state x is fixed. -/
def future (P : Problem g) (x : H g) (u : Input g) (y : Path g) : Prop :=
  ∀ L : ℝ, 0 ≤ L → Heat P L x u y

/-- Excess integrand. Subtract m inside the integral on an infinite interval. -/
def density (P : Problem g) (u : Input g) (y : Path g) (t : ℝ) : ℝ :=
  running P (y t) (u t) - m P

/-- Attainable half-line excesses with the indicated increments and evolution.
Integrability for every admissible control is a separate conclusion below. -/
def endCosts (P : Problem g) (k : ℕ) (A : ℝ) (D : Set ℝ) (b : H g)
    (evolves : Input g → Path g → Prop) : Set ℝ :=
  {r | ∃ u y, enveloped P k A D b u ∧ evolves u y ∧
    IntegrableOn (density P u y) D ∧ r = ∫ t in D, density P u y t}

/-- The domain of exit values (2.2). -/
def exits (P : Problem g) (k : ℕ) (b : H g) : Set ℝ :=
  endCosts P k (scales P).exitAmp (Iic 0) b (past P)

/-- The domain of entrance values (2.3), with its own independent input. -/
def entries (P : Problem g) (k : ℕ) (R : ℝ) (x b : H g) : Set ℝ :=
  endCosts P k ((scales P).entryAmp R) (Ici 0) b (future P x)

/-- F_k(b). -/
def exitPrice (P : Problem g) (k : ℕ) (b : H g) : ℝ := sInf (exits P k b)

/-- I_{k,R}(x,b). -/
def entryPrice (P : Problem g) (k : ℕ) (R : ℝ) (x b : H g) : ℝ :=
  sInf (entries P k R x b)

/-- Every admissible input has a unique state on this end, with absolutely
integrable excess, and the least excess is attained. -/
def endDefined (P : Problem g) (k : ℕ) (A : ℝ) (D : Set ℝ) (b : H g)
    (evolves : Input g → Path g → Prop) : Prop :=
  (∀ u, enveloped P k A D b u → ∃ y, evolves u y ∧
    (∀ z, evolves u z → EqOn z y D) ∧ IntegrableOn (density P u y) D) ∧
  IsLeast (endCosts P k A D b evolves) (sInf (endCosts P k A D b evolves))

/-- Well-definedness and continuity of the two compact minima for every
candidate k, independent of the outcome of the comparisons (Proposition 3.2). -/
def endsDefined (P : Problem g) : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    (∀ b ∈ wells P, endDefined P k (scales P).exitAmp (Iic 0) b (past P)) ∧
    ContinuousOn (exitPrice P k) (wells P) ∧
    ∀ R : ℝ, 0 ≤ R →
      (∀ x ∈ initialBall g R, ∀ b ∈ wells P,
        endDefined P k ((scales P).entryAmp R) (Ici 0) b (future P x)) ∧
      ContinuousOn (fun z : H g × H g => entryPrice P k R z.1 z.2)
        (initialBall g R ×ˢ wells P)

/-- The entire first test at k and φ. The minimum of F_k−φ must be zero
on each component, including singleton components. Only values on M matter. -/
def succeeds (P : Problem g) (k : ℕ) (φ : H g → ℝ) : Prop :=
  8 ≤ k ∧ ContinuousOn φ (wells P) ∧ comparison P k φ ∧
  ∀ b ∈ wells P, IsLeast ((fun c => exitPrice P k c - φ c) '' connectedComponentIn (wells P) b) 0

/-! ## Matching, the selected label, and the two corollaries -/

/-- Adjusted entrance price on the entire steady set. -/
def score (P : Problem g) (k : ℕ) (φ : H g → ℝ) (R : ℝ) (x b : H g) : ℝ :=
  entryPrice P k R x b + φ b

/-- A_x of (2.7). Attainment is part of Theorem 2.4. -/
def correction (P : Problem g) (k : ℕ) (φ : H g → ℝ) (R : ℝ) (x : H g) : ℝ :=
  sInf (score P k φ R x '' wells P)

/-- E_x, including every tie in the adjusted entrance minimum. -/
def entranceLabels (P : Problem g) (k : ℕ) (φ : H g → ℝ) (R : ℝ) (x : H g) : Set (H g) :=
  {b ∈ wells P | score P k φ R x b = correction P k φ R x}

/-- Z. Componentwise contact makes this the whole argmin of F_k−φ on M. -/
def exitLabels (P : Problem g) (k : ℕ) (φ : H g → ℝ) : Set (H g) :=
  {c ∈ wells P | exitPrice P k c = φ c}

/-- All limits of all choices of nearest midpoint labels must belong to C.
This does not require realization of every member of C. -/
def midpointLimits (P : Problem g) (x : H g) (C : Set (H g)) : Prop :=
  ∀ T u y, optimizing P x T u y → ∀ b : ℕ → H g,
    (∀ j, b j ∈ wells P ∧ dist (y j (T j / 2)) (b j) = Metric.infDist (y j (T j / 2)) (wells P)) →
    ∀ c, Tendsto b atTop (𝓝 c) → c ∈ C

/-- Every continuous extension of any rescaled interior limit has these
endpoints. A convergent subsequence is itself one of the sequences quantified here. -/
def endpointLabels (P : Problem g) (x : H g) (E Z : Set (H g)) : Prop :=
  ∀ T u y, optimizing P x T u y → ∀ Γ : Path g,
    ContinuousOn Γ (Icc 0 1) → stateLimit T y Γ → Γ 0 ∈ E ∧ Γ 1 ∈ Z

/-- Starting at b in Z gives the same b along every optimizer, with only the
terminal exponential. The constants here are uniform on Z as in §10.4. -/
def terminalOnly (P : Problem g) (Z : Set (H g)) : Prop :=
  ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ ∀ b ∈ Z, ∀ T : ℝ, 0 < T →
    ∀ u y, Optimal P T b u y →
    ∃ p w a q, Adjoint P T y p ∧ Represents T u p w ∧ Triple P b a q ∧
      ∀ t ∈ Icc 0 T, tripleError (y t) (p t) (w t) b a q ≤
        ENNReal.ofReal (K * Real.exp (-μ * (T - t)))

/-- Ordered, strictly disjoint closed windows of length √T, with one steady
triple per window and the same optimizer representative on every window. -/
def visits (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) (j : ℕ) (η ε : ℝ) : Prop :=
  letI : Sub (H g) := @AddSubgroup.sub _ realAEEqGroup(dx g) (Lp ℝ 2 (dx g))
  ∃ (p : Path g) (w : Representative g) (s : Fin j → ℝ)
      (b : Fin j → H g) (a : Fin j → U g) (q : Fin j → H g),
    Adjoint P T y p ∧ Represents T u p w ∧
    (∀ i l, i < l → s i + Real.sqrt T < s l) ∧
    (∀ i l, i ≠ l → η ≤ ‖b i - b l‖) ∧
    ∀ i, 0 ≤ s i ∧ s i + Real.sqrt T ≤ T ∧ Triple P (b i) (a i) (q i) ∧
      ∀ t ∈ Icc (s i) (s i + Real.sqrt T),
        tripleError (y t) (p t) (w t) (b i) (a i) (q i) ≤ ENNReal.ofReal ε

end HeatRigidity
