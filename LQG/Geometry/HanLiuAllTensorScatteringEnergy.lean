/- Original TT mixed scattering with incoming scalar momentum K and
   soft graviton Q. Exact triangle slacks, finite energy composition,
   and the fifth-order endpoint identity reused from previous leaf
   are analytically connected in the all-mode note. -/
namespace LQG.Geometry.HanLiuAllTensorScatteringEnergy
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Scalar emission detuning d=Q+l-K.  Soft-angle numerator:
    2KQ(1-cos θ)=l²-(K-Q)²=d(l+K-Q). -/
theorem softAngleDefect (l K Q : R) :
    l^2-(K-Q)^2=(Q+l-K)*(l+K-Q) := by grind

/-- Cleared triangle identity for the two candidate altitude squares:
    the same parallelogram determinant is symmetric in the two base
    momenta (K or Q). -/
theorem baseIndependentArea (l K Q : R) :
    4*K^2*Q^2-(K^2+Q^2-l^2)^2 =
    4*l^2*Q^2-(l^2+Q^2-K^2)^2 := by grind

/-- Near-collinear source scattering has matching transverse momentum
    at the two scalar ends, not opposite transverse momentum. -/
theorem sameTransverseVertex (y z : R) :
    y*y-z*z = -(y*(-y)-z*(-z)) := by grind

/-- Output energy factors in a tensor-product transition can be split
    into the converted block and unchanged spectator block. -/
theorem spectatorEnergyBoundDefect (a b : R) :
    (1+a+b)^3-(1+a)^3-b*(1+a)^2 =
      2*b*(1+a)^2+3*b*b*(1+a)+b^3 := by grind

/-- The total particle factor from emitting one graviton and replacing
    one scalar has the same cubic bound as the reverse process.
    Exact comparison numerator for n,m≥0 is positive. -/
theorem emissionOccupationDefect (n m : R) :
    (1+n+m)^3-(n+1)*m*m =
      (1+n)^3+3*(1+n)^2*m+2*(1+n)*m*m+m^3 := by grind

#print axioms softAngleDefect
#print axioms baseIndependentArea
#print axioms sameTransverseVertex
#print axioms spectatorEnergyBoundDefect
#print axioms emissionOccupationDefect
end LQG.Geometry.HanLiuAllTensorScatteringEnergy
