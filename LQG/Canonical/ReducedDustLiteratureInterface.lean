import LQG.Canonical.CubicDustPhysicalRootApproximation
import LQG.Canonical.CubicDustMultitimeDiracInterface

/-! Literature interfaces for the established *reduced* canonical models.
The unbounded operator domain, self-adjointness, spectral calculus and
continuum estimates are external analytic data with exact provenance in
`notes/canonical-reduced-dust-literature-closure.md`. The Lean statements
below consume that data; no analytic existence is declared as an axiom.
In particular these interfaces do not assert the strict Brown spectral
branch, strong commutation of local HLL Hamiltonian densities, or a
normalizable no-dust Wheeler--DeWitt vacuum. -/
namespace LQG.Canonical.ReducedDustLiteratureInterface

universe u v w

/-- A unitary group as used on the full Gauss-reduced graph Hilbert
space. The pairing can be the physical complex Hilbert inner product.
The analytic realization and continuity of the group are external. -/
structure PhysicalUnitaryGroup (Time : Type u) (State : Type v)
    (Scalar : Type w) [Zero Time] [Add Time] [Neg Time] where
  pairing : State → State → Scalar
  evolve : Time → State → State
  zeroTime : ∀ x, evolve 0 x = x
  compose : ∀ t s x, evolve (t+s) x = evolve t (evolve s x)
  inverseLeft : ∀ t x, evolve (-t) (evolve t x) = x
  inverseRight : ∀ t x, evolve t (evolve (-t) x) = x
  isometric : ∀ t x y, pairing (evolve t x) (evolve t y) = pairing x y

/-- GT arXiv:0711.0119 §3.3 and HLL arXiv:2005.00883v3
Eqs.(31)--(38): a chosen whole-Hilbert positive self-adjoint realization,
with Stone evolution. `SA`, `generates` are actual analytic predicates
to be instantiated by the unbounded-operator/spectral theorem bridge,
not Boolean flags certifying their own truth. -/
structure ReducedPositiveRoot (Time : Type u) (State : Type v)
    (Scalar : Type w) (Energy : Type) [Zero Time] [Add Time] [Neg Time]
    [Zero Energy] [LE Energy]
    (SA : (D : State → Prop) → ({x // D x} → State) → Prop)
    (generates : (D : State → Prop) → ({x // D x} → State) →
      (Time → State → State) → Prop) where
  D : State → Prop
  H : {x // D x} → State
  realPair : State → State → Energy
  nonnegative : ∀ x, 0 ≤ realPair x.val (H x)
  selfAdjoint : SA D H
  group : PhysicalUnitaryGroup Time State Scalar
  stone : generates D H group.evolve

/-- Positive reduced evolution acts on *every* normalizable state,
not only on the Hamiltonian's (possibly proper) operator domain. -/
theorem wholeHilbertPairing {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (U : PhysicalUnitaryGroup Time State Scalar) (t : Time) (x y : State) :
    U.pairing (U.evolve t x) (U.evolve t y) = U.pairing x y := U.isometric t x y

/-- Exact pullback of an observable in the reduced description;
its expectation pairing is unchanged when both states are transported. -/
def pullback {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (U : PhysicalUnitaryGroup Time State Scalar) (t : Time) (A : State → State) :
    State → State := fun x => U.evolve (-t) (A (U.evolve t x))

theorem observableTransport {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (U : PhysicalUnitaryGroup Time State Scalar) (t : Time) (A : State → State)
    (x y : State) :
    U.pairing x (pullback U t A y) = U.pairing (U.evolve t x) (A (U.evolve t y)) := by
  rw [← U.isometric t x (pullback U t A y)]
  unfold pullback
  rw [U.inverseRight]

/-- The special-loop nonrotational-dust solution formula (Zhang--Ma,
PLB 847 (2023) 138297 Eqs.(29)--(41)) can be used on a domain admitting
an integrable exponential action. For independent local dust times this
requires the strong joint compatibility of the chosen generators;
individual symmetric primitive operators alone do not supply it.
The finite-shift solution is the exact integrated equation. -/
def ShiftSolution {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (U : PhysicalUnitaryGroup Time State Scalar) (ψ : Time → State) : Prop :=
    ∀ t s, ψ (s+t) = U.evolve s (ψ t)

theorem specialLoopSolution {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (U : PhysicalUnitaryGroup Time State Scalar) (x : State) :
    ShiftSolution U (fun t => U.evolve t x) := by
  intro t s
  exact U.compose s t x

/-- In this integrable sector the evaluation at clock zero recovers
exactly the initial datum, which also fixes the physical inner product. -/
theorem specialLoopUnique {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (rightZero : ∀ t : Time, t+0=t)
    (U : PhysicalUnitaryGroup Time State Scalar) (ψ : Time → State)
    (h : ShiftSolution U ψ) : ∀ t, ψ t = U.evolve t (ψ 0) := by
  intro t
  have h' := h 0 t
  rwa [rightZero] at h'

theorem specialLoopPairing {Time : Type u} {State : Type v} {Scalar : Type w}
    [Zero Time] [Add Time] [Neg Time]
    (rightZero : ∀ t : Time, t+0=t)
    (U : PhysicalUnitaryGroup Time State Scalar) (ψ χ : Time → State)
    (hp : ShiftSolution U ψ) (hc : ShiftSolution U χ) (t : Time) :
    U.pairing (ψ t) (χ t) = U.pairing (ψ 0) (χ 0) := by
  rw [specialLoopUnique rightZero U ψ hp t,
      specialLoopUnique rightZero U χ hc t, U.isometric]

/-- Han--Liu arXiv:2005.00988v1 §6 Eqs.(6.32)--(6.37), after
semiclassical reduction on a regular, fixed-sign branch. `lattice μ i`
is the *classical* equation-of-motion row after that first limit;
`continuum i` is its Einstein--dust row. A nonnegative rational error
certificate bounds the actual scalar discrepancy at positive rational
lattice scales μ (cofinal refinements suffice). The sign/regularity
predicates refer to the chosen classical solution and its stencil.
There is no quantum-simultaneous refinement assertion here. -/
structure OrderedEOMInterface (Row : Type u) (Value : Type v)
    (regularBranch : Rat → Prop) where
  lattice : Rat → Row → Value
  continuum : Row → Value
  discrepancy : Value → Value → Rat
  nonnegative : ∀ a b, 0 ≤ discrepancy a b
  bound : Rat
  boundNonneg : 0 ≤ bound
  radius : Rat
  radiusPos : 0 < radius
  valid : ∀ μ, 0 < μ → μ < radius → regularBranch μ
  residual : ∀ μ i, 0 < μ → μ < radius → regularBranch μ →
    discrepancy (lattice μ i) (continuum i) ≤ bound*μ

/-- Every certified row converges at its stated ordered O(μ) rate.
In particular, no estimate for a sequence of quantum Hilbert spaces
or strong resolvent refinement is implicitly used. -/
theorem orderedResidual {Row : Type u} {Value : Type v}
    {regularBranch : Rat → Prop} (I : OrderedEOMInterface Row Value regularBranch)
    (i : Row) (μ : Rat) (hm : 0 < μ) (hr : μ < I.radius) :
    I.discrepancy (I.lattice μ i) (I.continuum i) ≤ I.bound*μ :=
  I.residual μ i hm hr (I.valid μ hm hr)

/-- The verified nonnegative Brown branch arithmetic is reused from
the actual local-clock domain file, not inferred from root positivity. -/
theorem strictBrownBranch (c d : Rat) (hc : 0<c) (hd : 0≤d) (h : d<c) :
    0 < c^2-d^2 :=
  LQG.Canonical.CubicDustMultitimeDiracInterface.evenOddMargin c d hc hd h

#print axioms wholeHilbertPairing
#print axioms observableTransport
#print axioms specialLoopSolution
#print axioms specialLoopUnique
#print axioms specialLoopPairing
#print axioms orderedResidual
#print axioms strictBrownBranch
end LQG.Canonical.ReducedDustLiteratureInterface
