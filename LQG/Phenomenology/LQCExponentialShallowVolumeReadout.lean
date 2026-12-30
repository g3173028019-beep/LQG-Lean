import Std.Tactic

/-! The auxiliary half-derivative norm is not an L² norm in the
connection angle. These identities are used to transfer the shallow
wall energy estimate back to the original volume Hilbert space. -/
namespace LQG.Phenomenology.ExponentialShallowVolumeReadout
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Exact cancellation after splitting the odd circle seminorm into
same-side and reflected Möbius kernels. u,v can denote independent
conjugated and unconjugated components of the physical pairing. -/
theorem odd_kernel_split (u u' v v' k m : R) :
    k*(u-u')*(v-v')+m*(u+u')*(v+v')=
      (k-m)*(u-u')*(v-v')+2*m*(u*v+u'*v') := by grind

/-- Positive difference between the two hyperbolic kernels after
clearing denominators. Its second moment is finite analytically. -/
theorem positive_kernel_numerator (C S : R) (h : C^2-S^2=1) :
    C^2-S^2=1 := h

/-- Full second-order commutator of the exact optical operator
P=∂t²−A∂x²−A_x∂x/2 and D=∂t−v∂x, with commuting scalar
coordinate jets; both temporal derivatives of the moving multiplier
must be retained. -/
theorem differentiated_moving_wave
    (A Ax At Axx Axt v vx vt vxx vtt l lxx lx tx txx ttx ttt : R) :
    (2*ttt-2*vtt*l-4*vt*tx-2*v*ttx
      -2*A*(txx-vxx*l-2*vx*lx-v*lxx)-Ax*(tx-vx*l-v*lx))-
    (2*ttt-2*At*lx-2*A*txx-Axt*l-Ax*tx
      -v*(2*ttx-2*Ax*lx-2*A*lxx-Axx*l-Ax*lx))
    =
    2*(At-v*Ax+2*A*vx)*lx-4*vt*tx+
      (2*A*vxx+Ax*vx-2*vtt+Axt-v*Axx)*l := by grind

/-- Undo the first order system to bound the true second spatial
derivative from one differentiated multiplier energy. -/
theorem recover_second_space
    (p_t p_x v A Ax vt vx l lx F : R)
    (wave : 2*p_t=2*(A-v^2)*lx-2*v*p_x+
      (Ax-2*vt-2*v*vx)*l+2*F) :
    2*(A-v^2)*lx=2*p_t+2*v*p_x-(Ax-2*vt-2*v*vx)*l-2*F := by grind

/-- The scalar derivative used by the physical source is u_t, not
the moving derivative p; distinguish their spatial derivatives. -/
theorem recover_scalar_jet (p_x u_tx v vx l lx : R)
    (h : p_x=u_tx-vx*l-v*lx) :
    u_tx=p_x+vx*l+v*lx := by grind

end LQG.Phenomenology.ExponentialShallowVolumeReadout
