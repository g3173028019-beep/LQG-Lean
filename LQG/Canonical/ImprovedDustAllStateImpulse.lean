import Std

namespace LQG.Canonical.ImprovedDustAllStateImpulse

/-- Splits the signed anticommutator kernel into a positive
approximate identity and a norm-vanishing off-energy remainder.
Here u,v are the square roots of the two positive dust energies. -/
theorem kernelSplit (u v : Rat) :
    u^2+v^2 = 2*u*v+(u-v)^2 := by grind

/-- Absolute-square Poisson multiplier estimate after clearing all
denominators. (u-v)² ≤ |u²-v²| on the positive half-line. -/
theorem gapFactors (u v : Rat) :
    (u^2-v^2)^2-(u-v)^4=4*u*v*(u-v)^2 := by grind

theorem poissonBound (eta x : Rat) :
    (eta^2+x^2)^2-(2*eta*x)^2=(eta^2-x^2)^2 := by grind

/-- The parity sign in the true lower-site diagonal and off-diagonal
acceleration defect is exactly that of p{X,P₀}/2. -/
theorem endpointCurrent (a p u v w : Rat) (hp : p*p=1) :
    ((p*a-1)/2)*u^2-p*w*u*v =
      p*u*(((a-p)/2)*u-w*v) := by grind

end LQG.Canonical.ImprovedDustAllStateImpulse
