/- Exact polarized canonical local constraints and beat-current
   coefficients. The physical graph Hessian and continuum transfer
   are analytic, not a renormalized graviton stress tensor. -/
namespace LQG.Geometry.HLLTensorLocalDustFlux
open Lean.Grind
variable {R:Type} [CommRing R]
-- K diag(H,H+v/2,H-v/2), multiply kinetic difference by 4.
theorem polarized_scalar_kinetic (h v:R):
 (2*h)*(2*h)+(2*h+v)*(2*h+v)+(2*h-v)*(2*h-v)-(6*h)*(6*h)
 = -24*h*h+2*v*v := by grind
-- Mixed momentum constraint numerator: (u_x/2)(-v/2)
-- plus (-u_x/2)(v/2), multiplied by four.
theorem polarized_momentum (u v:R):
 u*(-v)+(-u)*v= -2*u*v := by grind
-- In the exact diagonal log-metric chart pi_u is the difference
-- of the two mixed transverse momenta.
theorem canonical_polarized_pair (p u v s t:R):
 p*s+(p+u)*(t+v)+(p-u)*(t-v)=p*s+2*p*t+2*u*v := by grind
-- Re of i(r conj L_q - q L_r), L_j=alpha_j+i beta_j.
theorem beat_current_real_coeff (q r bq br:R):
 -(r*(-bq)-q*br)=r*bq+q*br := by grind
#print axioms polarized_scalar_kinetic
#print axioms polarized_momentum
#print axioms canonical_polarized_pair
#print axioms beat_current_real_coeff
end LQG.Geometry.HLLTensorLocalDustFlux
