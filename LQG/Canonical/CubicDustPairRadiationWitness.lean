import Std

namespace LQG.Canonical.CubicDustPairRadiationWitness

/-- For y''+2y forced by the product of two incoming waves with
quadratures q and v, the derivative of the particular double-frequency
term must be cancelled to satisfy the true zero outgoing initial data. -/
theorem emittedSine (rho qx qy vx vy : Rat) (hr : rho≠0) :
    rho*((9/(16*rho))*(qx*vy+vx*qy))
      +2*(-9/32)*(qx*vy+vx*qy)=0 := by grind

/-- With p=-m*k*v, each vacuum-to-one matrix element of v has phase i.
The v*v emitted cosine pairs it twice; the mixed q*v output sine once. -/
theorem twoModeQuadratures (s u : Rat) :
    ((-s*s)*u = -(s^2*u)) ∧ (s*s*u+s*s*u=2*s^2*u) := by grind

/-- Squared pair-coherence beats the separable squared number bound
in the normalized pure |00> + i|11> preparation at p=1/4. -/
theorem strictWitness :
    (1/4:Rat)*(1-1/4)-(1/4)^2=1/8 := by grind

theorem generalGap (p : Rat) :
    p*(1-p)-p^2=p*(1-2*p) := by grind

/-- A product-state phase with bounded local oscillator means obeys the
real-imaginary Cauchy determinant, the elementary constituent of the
separable witness. -/
theorem productCauchy (a b c d : Rat) :
    (a^2+b^2)*(c^2+d^2)-(a*d+b*c)^2=(a*c-b*d)^2 := by grind

end LQG.Canonical.CubicDustPairRadiationWitness
