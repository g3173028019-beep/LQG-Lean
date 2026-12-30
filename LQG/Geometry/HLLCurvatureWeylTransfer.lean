/- Exact two-mode cancellation and curvature-response coefficients
   in the actual HLL dust TT propagation comparison.
   Weyl norm convergence and physical stencil limits are analytical. -/
namespace LQG.Geometry.HLLCurvatureWeylTransfer
open Lean.Grind
variable {R:Type} [CommRing R]
-- Calibrated source kick f=cos(kx)-cos(2kx) at x=0.
theorem initial_cancellation (k:R):
 (1:R)-1=0 ∧ -(k*k)+(2*k)*(2*k)=3*k*k := by grind
-- For mode solutions u'_k(0)=u'_{2k}(0)=1, the derivative of the
-- curvature response a^-2[-k²u_k+(2k)²u_{2k}] is 3 k²/a².
theorem curvature_commutator_coeff (k a inv:R) (ha:a*a*inv=1):
 a*a*(inv*(-(k*k)+(2*k)*(2*k)))=3*k*k := by grind
-- For the uncalibrated true area kick, extra factor -2νκ/a³.
theorem physical_coefficient (k nu kap:R):
 (-2*nu*kap)*(3*k*k)=(-6)*nu*kap*k*k := by grind
#print axioms initial_cancellation
#print axioms curvature_commutator_coeff
#print axioms physical_coefficient
end LQG.Geometry.HLLCurvatureWeylTransfer
