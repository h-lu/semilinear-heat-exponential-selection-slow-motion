module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Exponential selection and slow motion among optimal steady states of the semilinear heat equation

Haibo Lu, 38-page version e9c5cfae9ac5b48c4c85e6aa3e5810b670a5a6c8.
Statement audit only. The six marked bodies are open. No theorem below is used as a premise.

The interface through HeatSelection.Switch.Spectral.OnIntervals is extracted from Haibo Lu's Apache-2.0
HeatProof (2026), 92e35d24af9a2e3039470322099f60d33ad74e6a. Source ranges are
in tools/slices.py. Old equation numbers and target references in that block refer
to the earlier paper. Its D and the open observation shell differ by a null sphere.
The old spectral coordinates are (state, negative adjoint). New definitions begin
in HeatRigidity. There are no assumptions of finite wells, isolated optima,
spectral stability, a pre-existing value limit or a terminal constraint.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatSelection

/-- Dimension, actuator radius and domain radius. -/
structure Geometry where
  n : ℕ
  r : ℝ
  R : ℝ

/-- The range of dimensions and the strict nesting of the two balls. -/
def Allowed (g : Geometry) : Prop :=
  1 ≤ g.n ∧ g.n ≤ 3 ∧ 0 < g.r ∧ g.r < g.R

/-- The ambient real Euclidean space with its Euclidean norm. -/
abbrev Space (g : Geometry) := EuclideanSpace ℝ (Fin g.n)

/-- The open state domain Ω. -/
def domain (g : Geometry) : Set (Space g) := Metric.ball 0 g.R

/-- The open actuation domain ω. -/
def actuator (g : Geometry) : Set (Space g) := Metric.ball 0 g.r

/-- Observation on D includes the inner interface. -/
def exterior (g : Geometry) : Set (Space g) := domain g \ actuator g

/-- Support region for the smooth functions in the two constructions. -/
def annulus (g : Geometry) : Set (Space g) := domain g \ Metric.closedBall 0 g.r

/-- Spatial volume on Ω. -/
def dx (g : Geometry) : Measure (Space g) := volume.restrict (domain g)

/-- Spatial volume on ω. -/
def du (g : Geometry) : Measure (Space g) := volume.restrict (actuator g)

/-- Spatial volume on D. -/
def dz (g : Geometry) : Measure (Space g) := volume.restrict (exterior g)

/-- Time integration on a segment. Its endpoints have zero measure. -/
def dt (l r : ℝ) : Measure ℝ := volume.restrict (Icc l r)

/-- Real state Hilbert space. -/
abbrev H (g : Geometry) : Type := Lp ℝ 2 (dx g)

/-- Real actuator Hilbert space. -/
abbrev U (g : Geometry) : Type := Lp ℝ 2 (du g)

/-- State or adjoint path. Values outside its stated interval are immaterial. -/
abbrev Path (g : Geometry) := ℝ → H g

/-- A time representative of the distributed control. -/
abbrev Input (g : Geometry) := ℝ → U g

/-- One fixed tracking problem. Only the restriction of z to D enters it. -/
structure Problem (g : Geometry) where
  β : ℝ
  f : ℝ → ℝ
  z : Space g → ℝ

variable {g : Geometry}

/-- Standing assumptions, with no growth restriction on the reaction. -/
def Model (P : Problem g) : Prop :=
  Allowed g ∧ 0 < P.β ∧ ContDiff ℝ 3 P.f ∧ Monotone P.f ∧ P.f 0 = 0 ∧
    MemLp P.z ∞ (dz g)

/-- Closed spatial L∞ ball, within H. -/
def BoundedBy (x : H g) (R : ℝ) : Prop :=
  ∀ᵐ ξ ∂dx g, |x ξ| ≤ R

/-! ## The Dirichlet graph over the reals and its complexification -/

variable {𝕜 : Type} [RCLike 𝕜]

/-- A globally smooth function with compact support contained in the indicated open set. -/
def Test (O : Set (Space g)) (φ : Space g → 𝕜) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- Coordinate derivative of a smooth test in the real base variables. -/
def partialAt (i : Fin g.n) (φ : Space g → 𝕜) (ξ : Space g) : 𝕜 :=
  fderiv ℝ φ ξ (EuclideanSpace.single i (1 : ℝ))

/-- Weak spatial derivative on Ω, tested against real scalar functions. -/
def WeakD (i : Fin g.n) (v w : Lp 𝕜 2 (dx g)) : Prop :=
  ∀ φ : Space g → ℝ, Test (domain g) φ →
    (∫ ξ, φ ξ • w ξ ∂dx g) = -(∫ ξ, partialAt i φ ξ • v ξ ∂dx g)

/-- The gradient and zero trace via H¹ approximation by interior tests.
Only the value and the first derivatives enter this closure. -/
def ZeroTrace (v : Lp 𝕜 2 (dx g)) (G : Fin g.n → Lp 𝕜 2 (dx g)) : Prop :=
  (∀ i, WeakD i v (G i)) ∧
  ∃ φ : ℕ → Space g → 𝕜, (∀ k, Test (domain g) (φ k)) ∧
    Tendsto (fun k => eLpNorm (fun ξ => φ k ξ - v ξ) 2 (dx g)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm (fun ξ => partialAt i (φ k) ξ - G i ξ) 2 (dx g))
      atTop (𝓝 0)

/-- The graph h = Δv with v in H²(Ω) ∩ H¹₀(Ω). All weak second partials are in L². -/
def Dirichlet (v h : Lp 𝕜 2 (dx g)) : Prop :=
  ∃ (G : Fin g.n → Lp 𝕜 2 (dx g)) (D : Fin g.n → Fin g.n → Lp 𝕜 2 (dx g)),
    ZeroTrace v G ∧ (∀ i j, WeakD j (G i) (D i j)) ∧ h = ∑ i, D i i

/-- Time derivative v and spatial Laplacian h on [s,T].
The primitive identity is in the state Hilbert space at every time. -/
def Derivatives (s T : ℝ) (y v h : Path g) : Prop :=
  MemLp v 2 (dt s T) ∧ MemLp h 2 (dt s T) ∧
  (∀ t ∈ Icc s T, y t = y s + ∫ τ, v τ ∂dt s t) ∧
  ∀ᵐ t ∂dt s T, Dirichlet (y t) (h t)

/-- Admissible controlled heat equation. The strong equation holds on each
positive-time interval (§2.1). At zero only the H trace is prescribed. -/
def Heat (P : Problem g) (T : ℝ) (x : H g) (u : Input g) (y : Path g) : Prop :=
  0 ≤ T ∧ MemLp u 2 (dt 0 T) ∧ ContinuousOn y (Icc 0 T) ∧ y 0 = x ∧
  ∀ s : ℝ, 0 < s → s < T →
    ∃ v h F : Path g, Derivatives s T y v h ∧ MemLp F 2 (dt s T) ∧
      ∀ᵐ t ∂dt s T, ∀ᵐ ξ ∂dx g,
        F t ξ = P.f (y t ξ) ∧
        v t ξ - h t ξ + F t ξ = (actuator g).indicator (fun q => u t q) ξ

/-- All steady solutions, before optimizing. -/
def Steady (P : Problem g) (a : H g) (b : U g) : Prop :=
  ∃ h : H g, Dirichlet a h ∧ ∀ᵐ ξ ∂dx g,
    -h ξ + P.f (a ξ) = (actuator g).indicator (fun q => b q) ξ

/-! ## Global costs and minimizers -/

/-- Observation residual a.e. on D. -/
def residual (P : Problem g) (y : H g) (ξ : Space g) : ℝ := y ξ - P.z ξ

/-- The instantaneous cost ℓ, with the state observed only on D. -/
def running (P : Problem g) (y : H g) (u : U g) : ℝ :=
  ‖u‖ ^ 2 / 2 + P.β / 2 * ∫ ξ, (residual P y ξ) ^ 2 ∂dz g

/-- Total cost J on a feasible path. The terminal state is free. -/
def cost (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) : ℝ :=
  ∫ t, running P (y t) (u t) ∂dt 0 T

/-- Attainable costs at a fixed horizon and prescribed initial state. -/
def costs (P : Problem g) (T : ℝ) (x : H g) : Set ℝ :=
  {c | ∃ u y, Heat P T x u y ∧ c = cost P T u y}

/-- V_T(x). Attainment for nonnegative T is part of the first target. -/
def value (P : Problem g) (T : ℝ) (x : H g) : ℝ := sInf (costs P T x)

/-- A global minimum over every admissible competing control and state. -/
def Optimal (P : Problem g) (T : ℝ) (x : H g) (u : Input g) (y : Path g) : Prop :=
  Heat P T x u y ∧ ∀ v z, Heat P T x v z → cost P T u y ≤ cost P T v z

/-- Costs of all stationary pairs. -/
def steadyCosts (P : Problem g) : Set ℝ :=
  {c | ∃ a b, Steady P a b ∧ c = running P a b}

/-- Minimum cost of steady operation. -/
def m (P : Problem g) : ℝ := sInf (steadyCosts P)

/-- S, in state, input order. -/
def optima (P : Problem g) : Set (H g × U g) :=
  {q | Steady P q.1 q.2 ∧ ∀ a b, Steady P a b → running P q.1 q.2 ≤ running P a b}

/-- S_y, the states of all globally minimizing stationary pairs. -/
def wells (P : Problem g) : Set (H g) := Prod.fst '' optima P

/-- Right side of the adjoint on Ω, extended by zero from D. -/
def source (P : Problem g) (y : H g) (ξ : Space g) : ℝ :=
  P.β * (exterior g).indicator (residual P y) ξ

/-- Dirichlet adjoint at a stationary state. -/
def SteadyAdjoint (P : Problem g) (a p : H g) : Prop :=
  ∃ h : H g, Dirichlet p h ∧ ∀ᵐ ξ ∂dx g,
    -h ξ + deriv P.f (a ξ) * p ξ = source P a ξ

/-- The actual steady triple, using the minimizing pair and its adjoint. -/
def Triple (P : Problem g) (a : H g) (b : U g) (p : H g) : Prop :=
  (a, b) ∈ optima P ∧ SteadyAdjoint P a p ∧ ∀ᵐ ξ ∂du g, b ξ = -p ξ

/-- Backward adjoint with zero terminal value for a bounded optimal state. -/
def Adjoint (P : Problem g) (T : ℝ) (y p : Path g) : Prop :=
  ContinuousOn p (Icc 0 T) ∧ p T = 0 ∧
  ∃ v h : Path g, Derivatives 0 T p v h ∧
    ∀ᵐ t ∂dt 0 T, ∀ᵐ ξ ∂dx g,
      -v t ξ - h t ξ + deriv P.f (y t ξ) * p t ξ = source P (y t) ξ

/-- Time-dependent bounded controls used to evaluate pointwise estimates. -/
abbrev Representative (g : Geometry) : Type := ℝ → Lp ℝ ∞ (du g)

/-- A single continuous representative over the closed horizon.
It represents the original input a.e. and equals −B* p at every time. -/
def Represents (T : ℝ) (u : Input g) (p : Path g) (w : Representative g) : Prop :=
  ContinuousOn w (Icc 0 T) ∧
  (∀ᵐ t ∂dt 0 T, ∀ᵐ ξ ∂du g, w t ξ = u t ξ) ∧
  ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂du g, w t ξ = -p t ξ

/-- Complexified state space. -/
abbrev HC (g : Geometry) : Type := Lp ℂ 2 (dx g)

/-- The real multiplication coefficient M_a in (1.5). -/
def multiplier (P : Problem g) (a p : H g) (ξ : Space g) : ℝ :=
  (exterior g).indicator (fun _ => P.β) ξ - deriv (deriv P.f) (a ξ) * p ξ

/-- Two temporal end layers relative to the current interval. -/
def layers (K μ l r t : ℝ) : ℝ :=
  K * (Real.exp (-μ * (t - l)) + Real.exp (-μ * (r - t)))

/-- Estimate (1.6) at one fixed well on one closed segment.
The three essential suprema are taken separately. -/
def Residence (P : Problem g) (a : H g) (K μ l r : ℝ)
    (y : Path g) (w : Representative g) (p : Path g) : Prop :=
  ∃ b q, Triple P a b q ∧ ∀ t ∈ Icc l r,
    eLpNorm (fun ξ => y t ξ - a ξ) ∞ (dx g) +
    eLpNorm (fun ξ => w t ξ - b ξ) ∞ (du g) +
    eLpNorm (fun ξ => p t ξ - q ξ) ∞ (dx g) ≤ ENNReal.ofReal (layers K μ l r t)

/-- On a full horizon, with the free-end adjoint and representative of this input. -/
def AtWell (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) (a : H g) (K μ : ℝ) : Prop :=
  ∃ p w, Adjoint P T y p ∧ Represents T u p w ∧ Residence P a K μ 0 T y w p

/-- Uniform one-well property. The well may depend on the particular minimizer. -/
def OneWell (P : Problem g) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ T : ℝ, 0 < T → ∀ x : H g, BoundedBy x R →
      ∀ u y, Optimal P T x u y → ∃ a ∈ wells P, AtWell P T u y a K μ

/-- Complexified state and negative adjoint deviations. -/
abbrev Phase (g : Geometry) := HC g × HC g

/-- The graph Y = (ℋ_a − sI)X. Both diagonal domains are the Dirichlet domain.
The upper off-diagonal entry is extension after restriction to ω. -/
def Shift (P : Problem g) (a p : H g) (s : ℂ) (X Y : Phase g) : Prop :=
  ∃ h k : HC g, Dirichlet X.1 h ∧ Dirichlet X.2 k ∧ ∀ᵐ ξ ∂dx g,
    let V := Complex.ofReal (deriv P.f (a ξ))
    Y.1 ξ = h ξ - V * X.1 ξ + (actuator g).indicator (fun q => X.2 q) ξ - s * X.1 ξ ∧
    Y.2 ξ = Complex.ofReal (multiplier P a p ξ) * X.1 ξ - k ξ + V * X.2 ξ - s * X.2 ξ

/-- The tuple of first derivatives. Its Euclidean L² norm is specified below. -/
abbrev Gradient (g : Geometry) := Fin g.n → H g

section
variable {E : Type} {a b s t : ℝ}

/-- Translation of the time origin. -/
def offset (a : ℝ) (w : ℝ → E) (r : ℝ) := w (a + r)
end

namespace Switch.Spectral
variable {B : Type} [MetricSpace B] {U : ℕ → ℝ → B} {u : ℝ → B}

def OnIntervals (S : Set ℝ) (U : ℕ → ℝ → B) (u : ℝ → B) :=
  ∀ ⦃a b⦄, a ≤ b → Icc a b ⊆ S → TendstoUniformlyOn U u atTop (Icc a b)
end Switch.Spectral

end HeatSelection

namespace HeatRigidity

open HeatSelection

variable {g : Geometry}

/-! ## Distances, powers and observations (§1) -/

/-- The closed spatial L∞ ball, viewed in the H metric. -/
def initialBall (g : Geometry) (R : ℝ) : Set (H g) := {x | BoundedBy x R}

/-- Squared Hilbert product distance to the graph S. Both terms use the same pair. -/
def pairDistSq (P : Problem g) (y : H g) (u : U g) : ℝ :=
  sInf ((fun a : H g × U g => ‖y - a.1‖ ^ 2 + ‖u - a.2‖ ^ 2) '' optima P)

/-- The integral 𝒟 of the squared pair distance on [s,t]. -/
def dissipation (P : Problem g) (y : Path g) (u : Input g) (s t : ℝ) : ℝ :=
  ∫ r, pairDistSq P (y r) (u r) ∂dt s t

/-- Membership in one generalized eigenspace on the imaginary axis. In the
coordinates (w,−q), Shift is conjugate to ℋ_b − iν. Every iterate up to
the last application must belong to the two Dirichlet domains. -/
def imaginaryRoot (P : Problem g) (b p : H g) (v : Phase g) : Prop :=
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

/-- Theorem 1.2, including the unconditional well-definedness of N from
Lemma 6.1. OneWell is (E), with a time-independent label per optimizer. -/
theorem theorem_1_2 (P : Problem g) (_hP : Model P) :
    IsGreatest (counts P) (sSup (counts P)) ∧
    (initialObservation P ↔ depthBound P) ∧ (twoSidedObservation P ↔ OneWell P) := by
  sorry -- STATEMENT AUDIT ONLY

/-! ## The two alternatives for a fixed start (§1) -/

/-- A boundaryless embedded finite-dimensional C² submanifold, in graph charts.
π is a continuous linear left coordinate on each translated parametrization.
The parameter neighborhood is open in the whole Euclidean space, also for d = 0. -/
def embedded (M : Set (H g)) : Prop :=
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
def tripleError (y p : H g) (w : Lp ℝ ∞ (du g)) (b : H g) (a : U g) (q : H g) : ℝ≥0∞ :=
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

/-- Theorem 1.3, including the relative H-open neighborhood of a steady optimum. -/
theorem theorem_1_3 (P : Problem g) (_hP : Model P) (_hI : initialObservation P) :
    steadyGeometry P ∧
    (∀ x : H g, (∃ R : ℝ, 0 < R ∧ x ∈ initialBall g R) → ∃ A, dichotomy P x A) ∧
    (¬OneWell P → ∃ (R : ℝ) (O : Set (H g)) (b : H g),
      0 < R ∧ IsOpen O ∧ b ∈ wells P ∧ b ∈ initialBall g R ∩ O ∧
      ∀ x ∈ initialBall g R ∩ O, ∃ A, slow P x A) := by
  sorry -- STATEMENT AUDIT ONLY

/-! ## The fixed constants in §§3, 9 and Appendix B

This implements the paper's explicit choice. None of the constants are
existential parameters of a test. In particular they do not depend on k.
-/

/-- Eigenvalues of the positive Dirichlet Laplacian. Dirichlet has sign Δ. -/
def dirichletRates (g : Geometry) : Set ℝ :=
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
def charge (φ : H g → ℝ) (b p x : H g) : ℝ := φ b + ⟪p, x - b⟫_ℝ

/-- Definition 2.1. Only the start and the U-norm of the input are capped.
The two labels are independent and duration zero is included. -/
def comparison (P : Problem g) (k : ℕ) (φ : H g → ℝ) : Prop :=
  ∀ b a p c d q, Triple P b a p → Triple P c d q →
  ∀ x, inCap P x → ∀ t ∈ Icc 0 (4 * (k : ℝ) ^ 2),
  ∀ u y, Heat P t x u y → (∀ᵐ r ∂dt 0 t, ‖u r‖ ≤ (scales P).cap) →
    2 / (k : ℝ) * dissipation P y u 0 t ≤
      cost P t u y - m P * t - charge φ b p x + charge φ c q (y t) +
      (k : ℝ) * (‖x - b‖ ^ 2 + ‖y t - c‖ ^ 2)

/-- The input is a steady input plus a time-L² increment constrained a.e. on D.
The absolute value in the exponential gives the opposite signs on the two ends. -/
def enveloped (P : Problem g) (k : ℕ) (A : ℝ) (D : Set ℝ) (b : H g) (u : Input g) : Prop :=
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

/-- Theorem 2.3. The existence and continuity clauses secure the interpretations
of the constants and minima. The first test determines φ uniquely on M and
recovers the unrestricted infimum over positive times only as a conclusion. -/
theorem theorem_2_3 (P : Problem g) (_hP : Model P) :
    scalesDefined P ∧ endsDefined P ∧
    (initialObservation P ↔ ∃ k φ, succeeds P k φ) ∧
    (OneWell P ↔ ∃ k : ℕ, 8 ≤ k ∧ comparison P k (exitPrice P k)) ∧
    (∀ k φ, succeeds P k φ →
      (∀ b ∈ wells P, IsGLB (excessValue P b '' Ioi 0) (φ b)) ∧
      ∀ j ψ, succeeds P j ψ → EqOn φ ψ (wells P)) := by
  sorry -- STATEMENT AUDIT ONLY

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

/-- Theorem 2.4 for any successful first test. The common-label estimate is
uniform over matching starts in each ball. The prescribed x classification
uses the same number A in the minimum, the limit and the asymptotics. -/
theorem theorem_2_4 (P : Problem g) (_hP : Model P)
    (k : ℕ) (φ : H g → ℝ) (_hs : succeeds P k φ) :
    let Z := exitLabels P k φ
    (∀ R : ℝ, 0 ≤ R →
      (∀ x ∈ initialBall g R,
        let A := correction P k φ R x
        let E := entranceLabels P k φ R x
        IsLeast (score P k φ R x '' wells P) A ∧ dichotomy P x A ∧
        ((E ∩ Z).Nonempty → fast P x A ∧ midpointLimits P x (E ∩ Z)) ∧
        (Disjoint E Z → slow P x A ∧ endpointLabels P x E Z)) ∧
      ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ ∀ x ∈ initialBall g R,
        (entranceLabels P k φ R x ∩ Z).Nonempty → selected P x K μ) ∧
    (∀ b ∈ wells P, ∀ R : ℝ, BoundedBy b R → entranceLabels P k φ R b = {b}) ∧
    terminalOnly P Z ∧ (OneWell P ↔ Z = wells P) := by
  sorry -- STATEMENT AUDIT ONLY

/-- Ordered, strictly disjoint closed windows of length √T, with one steady
triple per window and the same optimizer representative on every window. -/
def visits (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) (j : ℕ) (η ε : ℝ) : Prop :=
  ∃ (p : Path g) (w : Representative g) (s : Fin j → ℝ)
      (b : Fin j → H g) (a : Fin j → U g) (q : Fin j → H g),
    Adjoint P T y p ∧ Represents T u p w ∧
    (∀ i l, i < l → s i + Real.sqrt T < s l) ∧
    (∀ i l, i ≠ l → η ≤ ‖b i - b l‖) ∧
    ∀ i, 0 ≤ s i ∧ s i + Real.sqrt T ≤ T ∧ Triple P (b i) (a i) (q i) ∧
      ∀ t ∈ Icc (s i) (s i + Real.sqrt T),
        tripleError (y t) (p t) (w t) (b i) (a i) (q i) ≤ ENNReal.ofReal ε

/-- Corollary 10.5. Separation is chosen before tolerance and the horizon
threshold. The actual windows and labels may depend on the optimizer. -/
theorem corollary_10_5 (P : Problem g) (_hP : Model P)
    (k : ℕ) (φ : H g → ℝ) (_hs : succeeds P k φ)
    (R : ℝ) (_hR : 0 ≤ R) (x : H g) (_hx : x ∈ initialBall g R)
    (_hd : Disjoint (entranceLabels P k φ R x) (exitLabels P k φ)) :
    ∀ j : ℕ, 2 ≤ j → ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      0 < T ∧ ∀ u y, Optimal P T x u y → visits P T u y j η ε := by
  sorry -- STATEMENT AUDIT ONLY

/-- Corollary 11.1. There is one ball for all K. The violating integer among
the finite initial windows may depend on the datum, horizon and optimizer. -/
theorem corollary_11_1 (P : Problem g) (_hP : Model P)
    (_hf : ¬∃ k φ, succeeds P k φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K →
      ∃ (O : Set (H g)) (l₀ : ℕ) (T₀ : ℝ),
        IsOpen O ∧ (initialBall g R ∩ O).Nonempty ∧ (l₀ : ℝ) + 1 < T₀ ∧
        ∀ x ∈ initialBall g R ∩ O, ∀ T : ℝ, T₀ ≤ T → ∀ u y, Optimal P T x u y →
          ∃ l : ℕ, l ≤ l₀ ∧ K < (1 + (l : ℝ)) ^ power P * window P y l := by
  sorry -- STATEMENT AUDIT ONLY

end HeatRigidity
