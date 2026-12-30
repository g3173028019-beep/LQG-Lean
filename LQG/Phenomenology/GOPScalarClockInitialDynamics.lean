import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockInitialDynamics

/-!
Finite commutator and coefficient identities for the original finite-graph
vacuum gravity time evolution. The actual Hilbert-space derivatives and
mesoscopic limits are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- The local position multiplier has opposite forward/backward increments. -/
theorem shift_position_increments (q d up dn : R) :
    q*(up+dn)-((q+d)*up+(q-d)*dn)=d*(dn-up) := by grind

/-- Original C affine factor multiplies the curvature commutator. -/
theorem vertex_commutator_row (q d up dn z b a r c : R) :
    q*((r-b*c)*z+b*a*(up+dn-2*z))-
      ((r-b*c)*q*z+b*a*((q+d)*up+(q-d)*dn-2*q*z))
      = b*a*d*(dn-up) := by grind

/-- Both original symmetric terms contribute, rather than just one order. -/
theorem symmetric_commutator_split (qbc cqb bqc cbq qcb bcq : R)
    (h1 : qbc=qcb) (h2 : cbq=bcq) :
    (qbc+bqc)-(cqb+cbq)=(qcb-cqb)+(bqc-bcq) := by grind

/-- The finite lattice phase records the curvature sign only in the
    commutator. Real diagonal symbols instead see the even part. -/
theorem reverse_phase_even_symbol (a v c : R) :
    a*(c+c-2)+v=a*(2*c-2)+v := by grind

theorem reverse_phase_odd_symbol (a d s : R) :
    a*d*(-s)=-(a*d*s) := by grind

/-- Factor local shift orientation into the classical coefficient. -/
theorem classical_derivative_coefficient_cleared (b ell a d rho : R)
    (ha : 4*rho*rho*a=1) (hd : d=2*rho) :
    rho*(2*b*ell*a*d)=b*ell := by grind

end Field

/-- Mesoscopic moving packet with alpha=3/4 gives local error R^-1/4. -/
theorem moving_packet_local_exponent :
    (1:Rat)/2-3/4=-(1/4) := by decide +kernel

/-- Joint gradient error at alpha=3/4 and radius window R^-1/16. -/
theorem moving_packet_uniform_exponent :
    (1:Rat)-3/4+2*(1/2-3/4)+2*(1/16)=-(1/8) := by decide +kernel

end LQG.Phenomenology.GOPScalarClockInitialDynamics
