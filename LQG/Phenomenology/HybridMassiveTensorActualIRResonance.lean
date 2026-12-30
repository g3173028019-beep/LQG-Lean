import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorActualIRResonance

/-! Source exact homogeneous scalar polar equations and zero-mode
Sturm reduction. The true mass-parametric eigenvalue continuity and
averaging argument are analytic in the associated proof. -/

section Field
variable {R : Type} [Field R]

/-- The sign-oriented density x obeys the original energy identity,
without division at the actual bounce. -/
theorem polar_density_transport
    (x xp H0 rho rhoc d di c : R)
    (hd:d=1+x^2) (hi:d*di=1)
    (hr:rho=rhoc*di) (hx:xp=2*c^2) :
    -2*rhoc*x*xp*di^2=
      -4*x*di*rho*c^2 := by grind

/-- Exact oscillatory logarithmic volume ratio. -/
theorem log_ratio_transport (x d di xp lo c2 : R)
    (hd:d=1+x^2) (hi:d*di=1)
    (hx:xp=1+c2) (hl:lo=2*x*di) :
    lo-2*x*xp*di= -2*x*di*c2 := by grind

theorem pressure_rewrite (c s p : R)
    (h:c^2+s^2=1) (hp:p=c^2-s^2) :
    1+3*p=6*c^2-2 := by grind

/-- Genuine rapidly oscillatory term can be integrated by parts
against the exact polar phase, rather than dropped pointwise. -/
theorem phase_primitive_identity (M f s c sp : R)
    (hs:sp=2*(M+f*s)*c) :
    2*M*c=sp-2*f*s*c := by grind

theorem weighted_phase_primitive (M f s c sp : R)
    (hs:sp=2*(M+f*s)*c) :
    2*M*f*c=f*sp-2*f^2*s*c := by grind

/-- Exact dimensionless Sturm potential before averaging. -/
theorem zero_mode_potential
    (H0 tb rho rhoc di A c2 q w : R)
    (hH:3*H0*tb=2) (hr:rho=rhoc*di)
    (hw:w=A*di) (hq:q=tb^2*H0^2*A^2*di^2*(1+3*c2)) :
    9*q=4*w^2*(1+3*c2) := by grind

theorem massless_limit_potential
    (w x c2 q di : R)
    (hi:(1+x^2)*di=1) (hw:w^2=di)
    (hc:c2=1) (hq:9*q=4*w^2*(1+3*c2)) :
    9*q=16*di := by grind

theorem averaged_ground_gap (q lam eig : R)
    (hq:9*q=4) (hl:lam=1) (he:eig=lam-q) :
    9*eig=5 := by grind

end Field

#print axioms log_ratio_transport
#print axioms weighted_phase_primitive
#print axioms zero_mode_potential
#print axioms averaged_ground_gap
end LQG.Phenomenology.HybridMassiveTensorActualIRResonance
