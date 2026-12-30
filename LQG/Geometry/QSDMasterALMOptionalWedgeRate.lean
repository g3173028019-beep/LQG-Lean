/- Genuine new-link wedge transition rate at large old spin.
   Integer spin-2 Haar Lie coefficient and spin-one angular trace.
   Actual finite-clock probability and physical graph sector in note. -/
namespace LQG.Geometry.QSDMasterALMOptionalWedgeRate
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For the real adjoint spin-one vector n, normalized n²=1,
    the spin-one cross norm subtracts |f×n|² from 2|f|². -/
theorem spinOneCrossRate (f2 dot2 : R) :
 2*f2-(f2-dot2)=f2+dot2 := by grind

/-- Compare the original old-old and added-link wedge rates. -/
theorem angleRatioCleared (c2 : R) :
 (1+c2)-(1-c2)=2*c2 ∧
 (1+c2)+(1-c2)=2 := by grind

/-- h^a=3 Tr(D τ^a)/W_l² has Haar adjoint covariance
    3/[l(l+1)(2l+1)^2]; at l=2 this is 1/50, cleared. -/
theorem spinTwoHaarCoefficient :
 (2:Nat)*(2+1)*(2*2+1)*(2*2+1)=3*50 := by decide

#print axioms spinOneCrossRate
#print axioms angleRatioCleared
#print axioms spinTwoHaarCoefficient
end LQG.Geometry.QSDMasterALMOptionalWedgeRate
