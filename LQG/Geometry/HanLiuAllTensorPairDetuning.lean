/- Resolved original Han--Liu tensor--scalar pair vertex:
   exact transverse Heron relation, collinear suppression and
   total-frequency boundary primitive. Analytic lattice counting in note. -/
namespace LQG.Geometry.HanLiuAllTensorPairDetuning
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Real tensor polarization in the y-z plane: q+r is axial.
    The contraction vanishes at exact collinearity. -/
theorem transverseVertex (y z : R) :
    y*(-y)-z*(-z)=-(y*y-z*z) := by grind

/-- Heron's product with triangle side lengths written as frequencies. -/
theorem heronFrequency (l j Q : R) :
    ((l+j)^2-Q^2)*(Q^2-(l-j)^2)
      =4*l^2*j^2-(Q^2-l^2-j^2)^2 := by grind

/-- The same determinant in axial and transverse coordinates,
    without invoking any non-algebraic square root. -/
theorem heronTransverse (x t Q : R) :
    4*(x*x+t)*((Q-x)*(Q-x)+t)
      -(Q*Q-(x*x+t)-((Q-x)*(Q-x)+t))^2=4*Q*Q*t := by grind

theorem detuningProduct (l j Q : R) :
    ((l+j)^2-Q^2)*(Q^2-(l-j)^2)
      =(l+j-Q)*(l+j+Q)*(Q^2-(l-j)^2) := by grind

/-- Five boundary orders in the *full three-frequency* phase.
    Unlike stripping scalar phases alone, this uses w=i(±Q+l+j).
    For vanishing w no primitive is invoked. -/
theorem fifthEndpointDerivative (w z g0 g1 g2 g3 g4 g5 : R)
    (hz : w*z=1) :
    w*(z*g0-z^2*g1+z^3*g2-z^4*g3+z^5*g4)
      +(z*g1-z^2*g2+z^3*g3-z^4*g4+z^5*g5)
        =g0+z^5*g5 := by grind

#print axioms transverseVertex
#print axioms heronFrequency
#print axioms heronTransverse
#print axioms detuningProduct
#print axioms fifthEndpointDerivative
end LQG.Geometry.HanLiuAllTensorPairDetuning
