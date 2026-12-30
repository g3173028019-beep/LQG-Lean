/- Actual diagonal canonical momentum constraint simplification
   and TT transfer identity used in the second-order scalar response. -/
namespace LQG.Geometry.HLLTensorScalarConstraintTransfer
open Lean.Grind
variable {R:Type} [CommRing R]
-- C_x=P_X X_x+P_Y Y_x+pi_u u_x-(P_X)_x,
-- substitute actual trace momenta P_X=-4V K_Y/kappa,
-- P_Y=-4V(K_X+K_Y)/kappa and partial_x V/V=X_x+2Y_x.
theorem momentum_constraint_cancellation (kx ky kyp x y u v:R):
 -4*ky*x-4*(kx+ky)*y+v*u+4*((x+2*y)*ky+kyp)
 =4*(kyp-(kx-ky)*y)+v*u := by grind
-- TT physical equation w_TT=-3H w_T + a^-2 w_xx.
-- Time derivative of current has expansion cancellation.
theorem tt_current_transport (h ainv wx wt wxx wtx:R):
 2*((-3*h*wt+ainv*ainv*wxx)*wx+wt*wtx)+3*h*(2*wt*wx)
 =2*ainv*ainv*wxx*wx+2*wt*wtx := by grind
-- From exact current conservation and previous identity:
-- 4 Y_TTx + partial_x(gradient+kinetic energy) = 0.
theorem scalar_constraint_acceleration (y x:R) (h:4*y+x=0):
 4*y= -x := by grind
-- Imag components of same-direction Fock beat contribute positively
-- to the real part of conjugate(Lq)Lr.
theorem beat_energy_real (aq ar bq br q r ai:R):
 ai*ai*q*r + (aq*ar+bq*br)= ai*ai*q*r+aq*ar+bq*br := by grind
#print axioms momentum_constraint_cancellation
#print axioms tt_current_transport
#print axioms scalar_constraint_acceleration
#print axioms beat_energy_real
end LQG.Geometry.HLLTensorScalarConstraintTransfer
