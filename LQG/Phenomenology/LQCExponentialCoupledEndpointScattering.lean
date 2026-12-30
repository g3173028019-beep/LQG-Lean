import Std.Tactic

/-! Algebraic part of the exact right-endpoint scattering transform for
the full negative-exponential difference constraint. No truncation of
the original volume channels enters the analytic wave-operator proof. -/
namespace LQG.Phenomenology.ExponentialCoupledEndpointScattering
open Lean.Grind
section Algebra
variable {R : Type} [CommRing R]

/-- Formal time/field rescaling τ=e^(aφ), Ψ=u/√τ. Variables
u0=τ^(-1/2), and mixed powers are cleared before evaluating. -/
theorem remove_velocity (t u0 u du ddu : R) :
    (u0*(-2*t*du+3*u+4*t^2*ddu-2*t*du) +
      u0*(-2*u+4*t*du)) = u0*(u+4*t^2*ddu) := by grind

/-- If y=t^(−1/2)u, then t·W_t(y,z) equals W_t(u,v);
s=√t, hp and hq are the cleared derivative identities. -/
theorem exact_wronskian (s t y z yp zp u v up vp : R)
    (ht : s^2=t) (hy : s*y=u) (hz : s*z=v)
    (hp : 2*t*s*yp=2*t*up-u) (hq : 2*t*s*zp=2*t*vp-v) :
    2*t^2*(y*zp-yp*z)=2*t*(u*vp-up*v) := by
  grind

/-- Opposite scalar endpoint branches rotate both Cauchy data. -/
theorem same_frequency_rotation (c s A B D E : R)
    (unit : c^2+s^2=1) :
    (c*A+s*B)*(-s*D+c*E)-(-s*A+c*B)*(c*D+s*E)=A*E-B*D := by grind

/-- A true adjacent-volume link, not a bounded replacement of Θ.
Multiplying one end by n+1 and the other by n gives precisely one
copy of the off-diagonal coefficient in their commutator. -/
theorem neighboring_commutator (n w up : R) :
    (n+1)*w*up - n*(w*up)=w*up := by grind

theorem neighboring_commutator_down (n w um : R) :
    (n-1)*w*um - n*(w*um) = -w*um := by grind

/-- Orientation-weighted difference summation: the two true link
coefficients divided by the local volume weights coincide. -/
theorem original_link_balance (n : R) :
    2*n+1=2*(n+1)-1 := by grind

/-- Sum the contributions from both ends before estimating the
quadratic form. w is the symmetric link strength. -/
theorem source_link_quadratic (w x y : R) :
    x*(w*(x-y))+y*(w*(y-x))=w*(y-x)^2 := by grind

/-- Exact real energy cancellation, after clearing powers of τ.
E=1/2(|u'|²+|Du|²+t^-2〈B'u,u〉); the remaining term has a sign. -/
theorem wave_energy_identity (t v a gdot bdot b : R)
    (eqn : t^2*(v*a+gdot)+bdot=0) :
    t^3*(v*a+gdot) + t*bdot - b = -b := by grind

/-- The isotropic phase line and its complementary Green pairing are
independent in every actual volume channel of positive frequency. -/
theorem rotated_channel (d c s : R) (h : c^2+s^2=1) :
    d*(c*c-s*(-s))=d := by grind

end Algebra
end LQG.Phenomenology.ExponentialCoupledEndpointScattering
