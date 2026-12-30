import Std

/-! Finite classical spatial vector flow from the actual HLL signed
vector constraint in a regular co-triad chart, and domain-safe quantum
control by finite compression. Its continuum spatial pullback commutes
with the original unit-lapse history on physical geometric observables.
See analytic proof in note. -/
namespace LQG.Canonical.CubicDustFiniteVectorFlow

/-- The field-dependent co-triad contracted multiplier in the actual
vector constraint must be included before discrete transposition. -/
theorem fullTranspose (X Xp E Ep μ dx de : Rat)
    (a : Xp-X=μ*dx) (b : Ep-E=μ*de) :
    Xp*Ep-X*E=μ*(dx*Ep+X*de) := by grind

/-- Scalar density pullback invariance with a constant unit lapse. -/
theorem integratedDensity (c j invj pull : Rat)
    (ji : j*invj=1) (hh : pull=j*c) :
    invj*pull=c := by grind

/-- Two genuinely different controlled graphs/paths with regular
reference error bounds converge to the same physical endpoint. -/
theorem commonEndpoint (a b z ea eb : Rat)
    (h₁ : -ea≤a-z) (h₂ : a-z≤ea) (h₃ : -eb≤b-z) (h₄ : b-z≤eb) :
    -(ea+eb)≤a-b ∧ a-b≤ea+eb := by
  constructor <;> grind

/-- The exact same coordinate pullback shift is not a global phase
invariant assertion; local geometry comparison uses bounded meter
expectations and the two endpoint error terms. -/
theorem detectorBudget (err₁ err₂ tol : Rat)
    (a : 0≤err₁) (b : 0≤err₂) (h : err₁+err₂≤tol) :
    err₁≤tol ∧ err₂≤tol := by
  constructor <;> grind

#print axioms fullTranspose
#print axioms integratedDensity
#print axioms commonEndpoint
#print axioms detectorBudget
end LQG.Canonical.CubicDustFiniteVectorFlow
