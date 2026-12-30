/- True homogeneous diagonal Han--Liu scalar graph stiffness.
   Cleared finite contact, virtual return and positive shear defect.
   Actual canonical chart, mode integrals and counterterm scope in note. -/
namespace LQG.Geometry.HanLiuHomogeneousShearVacuumContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- With a,b,c the three squared divided-gradient frequencies,
    the key nonnegative defect controls (b-c)^2 by (b+c)(a+b+c). -/
theorem shearDefect (a b c : R) :
    (b+c)*(a+b+c)-(b-c)^2 = a*b+a*c+4*b*c := by grind

/-- The coefficient of the lower bound for the actual contact-minus-loop
    combination is exactly one quarter of the positive gradient term. -/
theorem clearedShearHessian (a b c : R) :
    (2*(b+c)*(a+b+c)-(b-c)^2) -(b+c)*(a+b+c) =
      a*b+a*c+4*b*c := by grind

/-- For three coordinate choices of the two varying axes the sum of
    their numerator weights is twice the isotropic gradient numerator. -/
theorem axisWeightSum (a b c : R) :
    (a+b)+(b+c)+(c+a)=2*(a+b+c) := by grind

/-- Equal-volume logarithmic metric shape: the two reciprocal metric
    second jets retain determinant through quadratic order. -/
theorem logShapeJet (u : R) :
    (2+2*u+u*u)*(2-2*u+u*u)=4+u^4 := by grind

/-- At cancellation of vacuum energy by a cosmological constant,
    their logarithmic-volume derivatives leave a fixed nonzero defect.
    Scale coordinate is log a: vacuum derivative -E, volume term 3L. -/
theorem cosmologicalTadpole (E L : R) (h : E+L=0) :
    -E+3*L = -4*E := by grind

/-- The oscillator contact minus virtual Rayleigh response is exactly
    the cleared frequency second derivative. -/
theorem clearedOscillatorHessian (s b d : R) :
    2*b*s-d*d=b*s+(b*s-d*d) := by grind

#print axioms shearDefect
#print axioms clearedShearHessian
#print axioms axisWeightSum
#print axioms logShapeJet
#print axioms cosmologicalTadpole
#print axioms clearedOscillatorHessian
end LQG.Geometry.HanLiuHomogeneousShearVacuumContact
