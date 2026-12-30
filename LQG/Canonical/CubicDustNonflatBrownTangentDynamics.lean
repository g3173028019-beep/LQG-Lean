import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustNonflatBrownTangentDynamics

section Ring
variable {R : Type} [CommRing R]
/-- All three original vector rows remain in the signed Brown displacement. -/
theorem signedDisplacement (c d₁ d₂ d₃ z a b e r : R) :
    (c+r*z)^2-(d₁+r*a)^2-(d₂+r*b)^2-(d₃+r*e)^2 =
      (c^2-d₁^2-d₂^2-d₃^2) +
      2*r*(c*z-d₁*a-d₂*b-d₃*e) + r^2*(z^2-a^2-b^2-e^2) := by grind

theorem vectorOnlyDisplacement (c d₁ d₂ d₃ r : R) :
    c^2-(d₁+r)^2-d₂^2-d₃^2 =
      (c^2-d₁^2-d₂^2-d₃^2)-2*r*d₁-r^2 := by grind
end Ring

/-- A sequence of two ladder factors can shift total oscillator number by
at most two; harmonic level difference is therefore at most four. -/
theorem harmonicBand (n m : Nat) (h₁ : n ≤ m+2) (h₂ : m ≤ n+2) (d : Nat) :
    1+d+2*n ≤ 1+d+2*m+4 ∧ 1+d+2*m ≤ 1+d+2*n+4 := by omega

/-- When a band entry can cross the top of a finite harmonic cutoff,
both its number labels remain within a fixed number of that support. -/
theorem harmonicSupport (n m cap : Nat) (h₁ : n ≤ m+2) (h₂ : m ≤ n+2)
    (h : n ≤ cap ∨ m ≤ cap) : n ≤ cap+2 ∧ m ≤ cap+2 := by omega

section Gap
variable {R : Type} [CommRing R]
/-- Exact two-variable Cauchy difference for the energy-gap telescope. -/
theorem cauchyGap (a b x y : R) :
    (a^2+b^2)*(x^2+y^2)-(a*x+b*y)^2 = (a*y-b*x)^2 := by grind

/-- The signed Brown commutator flow has negative vector-square coefficient. -/
theorem brownDoubleBracket (a b c : R) :
    -(2*a^2)-2*b^2-2*c^2 = -2*(a^2+b^2+c^2) := by grind
end Gap

#print axioms cauchyGap
#print axioms brownDoubleBracket
#print axioms signedDisplacement
#print axioms vectorOnlyDisplacement
#print axioms harmonicBand
#print axioms harmonicSupport
end LQG.Canonical.CubicDustNonflatBrownTangentDynamics
