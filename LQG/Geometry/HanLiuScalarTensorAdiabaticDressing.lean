/- Original Han--Liu signed source first mixed coefficient:
   finite superadiabatic scalar envelope, sharp-clock endpoint subtraction,
   and positive two-plane state preparation. Analytic all-mode bounds in note. -/
namespace LQG.Geometry.HanLiuScalarTensorAdiabaticDressing
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The inverse-frequency four-term endpoint primitive has the exact
    derivative defect of order four. w=iΩ, z=1/w. -/
theorem endpointDerivative (w z g0 g1 g2 g3 g4 : R) (hz : w*z=1) :
    w*(z*g0-z^2*g1+z^3*g2-z^4*g3) +
      (z*g1-z^2*g2+z^3*g3-z^4*g4) = g0-z^4*g4 := by
  grind

/-- WKB transport recurrence c'_(j+1)=c''_j+V c_j.
    The lower-symbol orders telescope; only the highest residual remains.
    Here a_j=c_j''+V c_j, b_j=c'_j and w=2iλ. -/
theorem envelopeResidual (w z a0 a1 a2 a3 a4 b1 b2 b3 b4 : R)
    (hz : w*z=1) (h1 : b1=a0) (h2 : b2=a1)
    (h3 : b3=a2) (h4 : b4=a3) :
    a0+z*a1+z^2*a2+z^3*a3+z^4*a4 -
      w*(z*b1+z^2*b2+z^3*b3+z^4*b4) = z^4*a4 := by
  grind

/-- Exact real dust coefficient c1=2/η solves the first recurrence
    and its second source vanishes V=-2/η². Cleared numerators. -/
theorem exactDustRecurrence (l z s : R) (h : l*z=1) :
    2*l*z*s^2-2*s^2=0 ∧ (-2)*z*s^3+(-2)*s^2*(-z*s)=0 := by grind

/-- A rank-two anti-Hermitian physical analyzer generator rotates the
    vacuum and a normalized finite pair direction without norm loss. -/
theorem rotationNorm (a b x y : R) (h : a*a+b*b=1) :
    (a*x-b*y)^2+(b*x+a*y)^2=x*x+y*y := by grind

/-- Endpoint change of preparation and analyzer adds their difference
    to the physical first-order transition; mixed products enter at
    second order, not the first. -/
theorem dressingLinearPart (h a d0 d1 r s : R) :
    (1+h*r)*(h*a+h*d0) - h*d1*(1+h*s)
      = h*(a+d0-d1)+h^2*(r*(a+d0)-d1*s) := by grind

#print axioms endpointDerivative
#print axioms envelopeResidual
#print axioms exactDustRecurrence
#print axioms rotationNorm
#print axioms dressingLinearPart
end LQG.Geometry.HanLiuScalarTensorAdiabaticDressing
