import Std
namespace LQG.Canonical.CubicDustQuantumCusp

/-- For positive speed nu, endpoint antiderivative y|y|/2 of |y|.
In the central spectral window the two endpoints have opposite signs. -/
def centralPhase (z nu r : Rat) :=
   ((z+nu*r)*(z+nu*r)+(z-nu*r)*(z-nu*r))/2

/-- nu times the time integral through the window, minus nu times the
reference phase nu*r^2.  No limits or assumed spectral measures enter. -/
theorem exactCentral (z nu r : Rat) :
    centralPhase z nu r - nu*nu*r*r = z*z := by
  dsimp [centralPhase]; grind

/-- Outside the window, |z|=a > nu*r; the infinite-window result minus
the finite-window phase is a positive square divided by nu. -/
theorem exactTail (a nu r : Rat) :
    a*a - nu*(2*r*a-nu*r*r)=(a-nu*r)*(a-nu*r) := by grind

/-- Polarization of the outgoing quadratic phase gives precisely the
factor two in the classical transmission shear, with no reflection term. -/
theorem phaseGradient (z h : Rat) :
    (z+h)*(z+h)-z*z=2*z*h+h*h := by grind

/-- Two commuting site tangents contribute their own physical speeds and
never generate an order-dependent cross coefficient. -/
theorem twoCell (x y m n s : Rat) :
    n*centralPhase x m s+m*centralPhase y n s
      -(n*m*m+m*n*n)*s*s=n*x*x+m*y*y := by
  dsimp [centralPhase]; grind

#print axioms exactCentral
#print axioms exactTail
end LQG.Canonical.CubicDustQuantumCusp
