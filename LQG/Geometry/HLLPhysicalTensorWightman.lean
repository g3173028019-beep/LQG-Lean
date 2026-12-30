/- Actual dust FRW normalized tensor mode F=e^(-i nu q eta)
   (1-i nu/(q eta))/sqrt(2q). Coefficient Wronskian and equation,
   curvature Wightman normalization are analytic. -/
namespace LQG.Geometry.HLLPhysicalTensorWightman
open Lean.Grind
variable {R:Type} [CommRing R]
-- x=1/(q eta), strip the unit phase and 1/sqrt(2q):
-- F=(1,-nu x), F'/q=(-x,nu(x²-1)).
theorem physical_mode_wronskian (x nu:R):
 1*(-nu*(x*x-1))+(-nu*x)*(-x)=nu := by grind
-- Squared norm and full coefficient after a second derivative.
theorem physical_mode_norm (x nu:R) (h:nu*nu=1):
 1*1+(-nu*x)*(-nu*x)=1+x*x := by grind
-- F''/q²=(2x²-1, nu*x-2nu*x³) and
-- F''+(q²-2/eta²)F=0.
theorem dust_mode_equation (x nu:R):
 (2*x*x-1)+(1-2*x*x)*1=0 ∧
 (nu*x-2*nu*x*x*x)+(1-2*x*x)*(-nu*x)=0 := by grind
-- Normalized Wronskian: imaginary difference before dividing by 2q.
theorem normalized_symplectic_sign (nu:R) (h:nu*nu=1):
 nu*(nu-(-nu))=2 := by grind
#print axioms physical_mode_wronskian
#print axioms physical_mode_norm
#print axioms dust_mode_equation
#print axioms normalized_symplectic_sign
end LQG.Geometry.HLLPhysicalTensorWightman
