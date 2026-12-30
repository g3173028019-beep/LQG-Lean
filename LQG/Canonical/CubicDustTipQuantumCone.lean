import Std

namespace LQG.Canonical.CubicDustTipQuantumCone

/-- The normalized two-layer upper turn.  Each component is a statement
about the actual bare HLL energy shell, not about a Gaussian surrogate. -/
theorem regularUpperContact :
    let B : Rat := 7/18
    let A := 1+B
    let c : Rat := 4/5
    let s : Rat := -3/5
    let e : Rat := 81/700
    let lam : Rat := 243/700
    let xi : Rat := 3/5
    c*c+s*s=1 ∧ 2*A*s*s=1 ∧ 4*A*B*(e+lam)=1 ∧
    e+xi*(e-2*lam)/3=0 ∧ e-xi*(e-2*lam)/3=2*e ∧
    0 < 1-xi ∧ 0 < 1+xi := by decide +kernel

/-- Derivative of a signed, ordered remote-edge plaquette in each of its
three imaginary quaternion directions. u and v are half-angle cosine and sine. -/
theorem directedPlaquetteDerivative (u v c s : Rat)
    (h₀ : u*u=(1+c)/2) (h₁ : v*v=(1-c)/2) (h₂ : 2*u*v=s) :
    2*u*v*s=s*s ∧ 2*(v*v+u*u*c)=1+c*c ∧
    2*u*u*s=(1+c)*s := by grind

/-- Determinant of the three distinct, cyclic, REMOTE-edge vector derivatives
after dropping nonzero row/column normalizations and the three co-triad lengths. -/
def cyclicMinor (a b : Rat) : Rat :=
  a*(a*a) + b*(b*b)

theorem vectorRankPolynomial (c : Rat) :
    cyclicMinor (1+c*c) (-(1-c*c))=2*c*c*(3+c^4) := by
  unfold cyclicMinor
  grind

theorem regularRankCertificate :
    cyclicMinor (1+(4/5 : Rat)^2) (-(1-(4/5 : Rat)^2))=68192/15625 ∧
    (0 : Rat)<68192/15625 := by decide +kernel

/-- The invariant staggered tangent has a genuinely independent scalar
response when all three true vector constraints stay zero. -/
theorem scalarSlopeAtTurn (e : Rat) :
    (e-2*(3*e))/3= -5*e/3 ∧
    ((e-2*(3*e))/3)*(3/5)*(6/25) = -6*e/25 := by grind

/-- Polynomial part of the radial/angular moment reduction:
A=R*T, B=R*(1-T), Q=A-B, with R the squared radial variable. -/
theorem splitting (r t : Rat) :
    r*t-r*(1-t)=r*(2*t-1) ∧
    (r*t-r*(1-t))^2=r^2*(2*t-1)^2 := by grind

end LQG.Canonical.CubicDustTipQuantumCone
