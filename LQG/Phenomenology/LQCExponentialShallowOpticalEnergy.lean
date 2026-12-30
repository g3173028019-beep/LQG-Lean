import Std.Tactic

/-! Conjugating the actual infinite LQC stencil to an exact scalar
wave on the sine circle and controlling the shallow moving wall
requires the true tridiagonal coefficients, not a Taylor truncation. -/
namespace LQG.Phenomenology.ExponentialShallowOpticalEnergy
open Lean.Grind
variable {R : Type} [CommRing R]

/-- After f_n/n sine transform, the two n±1 coefficients of Θ
are exactly those of −(2c sin(b/2)∂b)². The factors 2 clear halves. -/
theorem sine_shift_coefficients (n : R) :
    -(2*n^2+n)= -n*(2*n+1) ∧
    -(2*n^2-n)= -n*(2*n-1) := by grind

/-- Exact first order equations for p=u_t−v u_x and l=u_x, using
A as the square of optical speed. This retains the original 1/2 A_x
term; omitting it would spoil the downstream energy balance. -/
theorem drift_wave_reduction (v vx vt A Ax px l lx F : R) :
    2*A*lx+Ax*l+2*F-2*vt*l-2*v*(px+v*lx+vx*l)=
      2*(A-v^2)*lx-2*v*px+(Ax-2*vt-2*v*vx)*l+2*F := by grind

/-- The exact residual coefficient of the mixed p·l term in the
energy identity is −w v_t for w=1/√(A−v²). Bx denotes (A−v²)_x. -/
theorem drift_mixed_cancellation (v vx vt Ax Bx w : R)
    (hb : Bx=Ax-2*v*vx) :
    w*(Ax-2*vt-2*v*vx)-w*Bx= -2*w*vt := by grind

/-- Frozen-clock exact quadratic flux identity. p_t and l_t have
already had the original wave equation substituted; h=1/w,
B=h²=A−v², and hx=w(Ax−2vvx)/2. -/
theorem full_drift_balance
    (v vx vt A Ax w wx wt h hx ht p px l lx F : R)
    (hb : w*(A-v^2)=h) (hd : 2*hx=w*(Ax-2*v*vx)) :
    wt*p^2+2*w*p*((A-v^2)*lx-v*px+F)+w*p*(Ax-2*vt-2*v*vx)*l+
      ht*l^2+2*h*l*(px+v*lx+vx*l)
    =
    (2*hx*p*l+2*h*px*l+2*h*p*lx
      -(vx*w+v*wx)*p^2-2*v*w*p*px
      +(vx*h+v*hx)*l^2+2*v*h*l*lx)+
      (wt+vx*w+v*wx)*p^2+(ht-v*hx+vx*h)*l^2
      -2*w*vt*p*l+2*w*p*F := by grind

/-- Exact cancellation of the exponentially growing optical coefficient
on the shallow wall moving with ρ=a/c: cosh²−cosh·sinh is bounded. -/
theorem moving_wall_coefficient (C S E : R) (h : C-S=E) :
    C^2-C*S=C*E := by grind

/-- B remains positive precisely because the drift speed is
strictly subcharacteristic (ρ<1 in x variable), even where A≈1. -/
theorem shallow_gap_split (s v : R) :
    1+s-v^2=(1-v)*(1+v)+s := by grind

end LQG.Phenomenology.ExponentialShallowOpticalEnergy
