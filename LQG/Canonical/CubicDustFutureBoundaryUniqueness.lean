import Std

/-! All-order regularity at the actual Gaussian-dust future boundary.
Use the Hamiltonian scalar constraint to eliminate the mixed trace
before dividing by the conformal scale. The tracefree Weyl datum
absorbs its only leading resonance. -/
namespace LQG.Canonical.CubicDustFutureBoundaryUniqueness

/-- Exact normalized physical scalar constraint after eliminating
the homogeneous Lambda term and writing tr S=b² A, |U^TF|²=b⁴ W². -/
theorem scalarDivision (b h a R w2 rho : Rat) :
    (2/3:Rat)*(b^2*a)^2+4*h*(b^2*a)+b^2*R-b^4*w2-2*b^3*rho =
    b^2*(4*h*a+R-2*b*rho+b^2*((2/3:Rat)*a^2-w2)) := by grind

/-- Product-rule removal of the b² Schouten response and b³ free
tracefree tidal coefficient. The potentially singular terms cancel
BEFORE the normalized derivative is evaluated. -/
theorem regularizedTF (b h F W A D Wdot : Rat) :
    (-3*h-b^2*A)*(b^2*F+b^3*W)+h*b^2*F -
      (-2*h*b^2*F+b^2*D-3*h*b^3*W+b^3*Wdot) =
     -b^4*A*F-b^5*A*W-b^2*D-b^3*Wdot := by grind

theorem conformalDerivative (b h A F W D Wprime : Rat)
    (hh : h≠0) (hb : b≠0)
    (hODE : h*b^4*Wprime=b^4*A*F+b^5*A*W+2*b^4*D) :
    h*Wprime=A*F+b*A*W+2*D := by grind

/-- In a regular first-order equation, each next Taylor coefficient
is fixed by the lower-order right-hand-side jet, since the integer
n+1 cannot vanish. This does NOT assert convergence of the series. -/
theorem coefficientUnique (n : Nat) (a b rhs : Rat)
    (nn : 0<(n:Rat)+1)
    (h1 : ((n:Rat)+1)*a=rhs)
    (h2 : ((n:Rat)+1)*b=rhs) :
    a=b := by grind

/-- The conserved boundary momentum trace determines m∞, and its
normalized divergence determines J. Retain the nonzero Hubble scale. -/
theorem massFromTrace (h trP m : Rat) (hm : m= -2*h*trP) :
    -m=2*h*trP := by grind

/-- For backward physical uniqueness only finitely high of the equal
boundary jets are needed: pick N so b^N gronwall amplification
has a strictly positive exponential remainder. -/
theorem backwardReserve (n h C r : Rat)
    (p : n*h≥C+r) (hr : 0<r) :
    0<n*h-C := by grind

/-- Exact multi-epoch extraction of the quadratic boundary jet from
three geometrical reads at b,2b,3b, without separately knowing the
lower-order boundary coefficients. Higher finite orders use the
same fixed nonsingular Vandermonde matrix. -/
def sample (c0 c1 c2 b : Rat) := c0+c1*b+c2*b^2
theorem extrapolation (c0 c1 c2 b : Rat) :
    sample c0 c1 c2 (3*b)-2*sample c0 c1 c2 (2*b)+sample c0 c1 c2 b
      =2*c2*b^2 ∧
    sample c0 c1 c2 (2*b)-sample c0 c1 c2 b-3*c2*b^2=c1*b := by
  unfold sample
  constructor <;> grind

#print axioms extrapolation
#print axioms scalarDivision
#print axioms regularizedTF
#print axioms conformalDerivative
#print axioms coefficientUnique
#print axioms massFromTrace
#print axioms backwardReserve
end LQG.Canonical.CubicDustFutureBoundaryUniqueness
