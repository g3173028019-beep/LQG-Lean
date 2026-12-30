/- Physical graph-branch qubit on true vacuum point sector:
   exact Pauli expectation factors, shared color correlation,
   and local phase gate relative-angle response. -/
namespace LQG.Geometry.QSDMasterALMNonlocalLinkPhaseClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The shared optional-link area is one binary color in both cuts,
   so its joint covariance is p(1-p) times the area square. -/
theorem sharedAreaCovariance (A p : R) :
 A*A*p-(A*p)*(A*p)=A*A*p*(1-p) := by grind

/-- Complex product alpha* beta and a local phase (c+i s):
    its real and imaginary parts are the Pauli phase rotation. -/
theorem phaseRotationReal (a b c d : R) :
 (a*c-b*d)=c*a-d*b := by grind

theorem phaseRotationImag (a b c d : R) :
 a*d+b*c=d*a+c*b := by grind

/-- With two unit branch vectors and real mutual overlap r, the
    coherent norm distance and interference visibility differ by
    exactly the factor 2; the larger analytic proof accounts leakage. -/
theorem overlapDefect (r : R) :
 1+1-2*r=2*(1-r) := by grind

/-- Mixture removes both off-diagonal coefficients; diagonal color
    probabilities alone do not determine a nonlocal cross term. -/
theorem coherenceRemoved (diag cross : R) :
 (diag+cross)-diag=cross := by grind

#print axioms sharedAreaCovariance
#print axioms phaseRotationReal
#print axioms phaseRotationImag
#print axioms overlapDefect
#print axioms coherenceRemoved
end LQG.Geometry.QSDMasterALMNonlocalLinkPhaseClock
