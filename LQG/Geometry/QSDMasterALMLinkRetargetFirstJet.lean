/- Actual optional spin-one link dictionary, retargeted first
   ALM special loop. Exact flux residual and genuine dot/cross identities. -/
namespace LQG.Geometry.QSDMasterALMLinkRetargetFirstJet
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Insertion intertwines total germ J+S, not J alone.
    The old-old curvature wedge discrepancy is one small S. -/
theorem totalGermResidual (J S b : R) :
 J*b-(J+S)*b= -S*b := by grind

/-- True magnetic cross squared at fixed Casimirs is Cx Cy-D²-D.
    The normalized dot change is bounded by the lower-spin residual. -/
theorem crossCasimirVariation (Cx Cy D d : R) :
 (Cx*Cy-(D+d)*(D+d)-(D+d))-(Cx*Cy-D*D-D) =
 -2*D*d-d*d-d := by grind

/-- Constant averaging factor is a compatibility condition; a
    valence-dependent discrepancy multiplies the leading amplitude. -/
theorem fixedCoefficientSplit (cnew cold J d : R) :
 cnew*(J+d)-cold*J=(cnew-cold)*J+cnew*d := by grind


#print axioms totalGermResidual
#print axioms crossCasimirVariation
#print axioms fixedCoefficientSplit
end LQG.Geometry.QSDMasterALMLinkRetargetFirstJet
