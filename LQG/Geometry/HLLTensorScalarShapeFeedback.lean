/- Exact polarized diagonal canonical coefficients for TT-induced
   longitudinal scalar geometry acceleration. The full GR/graph
   transfer and quantum Hessian preparation are analytical. -/
namespace LQG.Geometry.HLLTensorScalarShapeFeedback
open Lean.Grind
variable {R:Type} [CommRing R]
-- Integrating 4Y_xx by parts against exp(-X+2Y) gives
-- 4 X_x Y_x - 8 Y_x², cancelling the mixed term.
theorem exact_reduced_curvature_coeff (x y u:R):
 (4*x*y-8*y*y)-4*x*y+6*y*y+u=-2*y*y+u := by grind
-- P_X=-4 volume K_Y/kappa; P_Y=-4 volume(K_X+K_Y)/kappa.
-- Their Hamiltonian derivatives T+U and 2T-2U imply
-- pure shape curvature forcing with kinetic contribution cancelling.
theorem scalar_shear_kinetic_cancel (T U:R):
 ((T+U)-(2*T-2*U))+(T+U)=4*U := by grind
-- U_tensor=a u_x²/(2 kappa); volume=a³.
-- Hence acceleration X-Y=u_x²/(2a²) and its excess
-- one-particle quadratic response is |w_x|²/a².
theorem one_particle_shape_coefficient (a ainv w:R) (ha:a*ainv=1):
 a*a*(ainv*ainv*w)=w := by grind
#print axioms exact_reduced_curvature_coeff
#print axioms scalar_shear_kinetic_cancel
#print axioms one_particle_shape_coefficient
end LQG.Geometry.HLLTensorScalarShapeFeedback
