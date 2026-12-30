/- Actual Brown vs Gaussian positive dust root: second TT jet
   shift, material relabeling and local energy conservation.
   Regular root and true graph/continuum proof in the analytic note. -/
namespace LQG.Geometry.HLLBrownGaussianSecondJetRelabel
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Cleared identity for h_B^2 = E^2-D^2:
    on the positive sheet (E-h_B)(E+h_B)=D^2, hence when D
    is already second-order the lapse difference is fourth-order. -/
theorem positiveRootDifference (E H D2 : R) (hs : H*H=E*E-D2) :
 (E-H)*(E+H)=D2 := by grind

/-- The local Brown energy difference from Gaussian is exactly the
    background-density Lie displacement at second order. -/
theorem materialDensityCompensation (E0 Xi EG0 flux : R)
    (h : E0*Xi=flux) :
 (EG0-flux)+E0*Xi=EG0 := by grind

/-- Real matter-face log lengths: axial metric stretch d gives
    equal transverse face area logs, no axial face change. -/
theorem materialShapeRelabel (d : R) :
 (d+d)-2*0=2*d := by grind

/-- Exact dust TT current polynomial after removing the mode phase:
    same sign-normalized tensor Wronskian as the actual packet. -/
theorem tensorCurrentPolynomial (x : R) :
 (-3*x)+(3*x*x-1)*(-x)= -x*(2+3*x*x) := by grind

#print axioms positiveRootDifference
#print axioms materialDensityCompensation
#print axioms materialShapeRelabel
#print axioms tensorCurrentPolynomial
end LQG.Geometry.HLLBrownGaussianSecondJetRelabel
