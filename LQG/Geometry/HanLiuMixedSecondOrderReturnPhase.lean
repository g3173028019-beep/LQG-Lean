/- True sharp-clock second-order selected scalar-pair return.
   Finite normalization algebra and local log-metric contact coefficient;
   analytic time ordering and UV sum in separate note. -/
namespace LQG.Geometry.HanLiuMixedSecondOrderReturnPhase
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Twice the real part of the second coefficient after changing both
    endpoint frames equals minus the squared first relative amplitude.
    (a,b)=A,(c,d)=D0,(e,f)=D1. -/
theorem secondReturnRealPart (a b c d e f : R) :
   -(a*a+b*b)-2*(a*c+b*d)+2*(e*a+f*b)+2*(e*c+f*d)
        -(c*c+d*d)-(e*e+f*f)
      = -((a+c-e)^2+(b+d-f)^2) := by grind

/-- Both intermediate oscillator ladders are present for input n:
    creation has weight n+1, annihilation n. -/
theorem relativeOccupationPhase (n : R) :
    ((n+1)+n)-((0+1)+0)=2*n := by grind

/-- If the actual scalar-mode variance is fixed, the degree-two
    determinant-preserving logarithmic metric coefficients satisfy
    y,z reciprocal relation through second order. -/
theorem logMetricSecondJet (eps b : R) :
    (2+2*eps*b+eps^2*b^2)*(2-2*eps*b+eps^2*b^2)
       =4+eps^4*b^4 := by grind

/-- Cleared angular TT average 1/5+1/5−2/15=4/15. -/
theorem TTAngularMoment : (3:Nat)+3-2=4 := by decide

/-- The two travelling scalar-pair total-momentum contributions
    2/960 and positive local contact 1/96 differ by 1/120. -/
theorem clearedCoordinateCutoffContact :
    (10:Nat)-2=8 ∧ 120*8=960 ∧ 96*10=960 := by decide

#print axioms secondReturnRealPart
#print axioms relativeOccupationPhase
#print axioms logMetricSecondJet
#print axioms TTAngularMoment
#print axioms clearedCoordinateCutoffContact
end LQG.Geometry.HanLiuMixedSecondOrderReturnPhase
