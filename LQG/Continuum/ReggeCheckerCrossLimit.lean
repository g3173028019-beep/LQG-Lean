import Init.Grind
/-! Coalescing true edge stencil; elementary pieces of the Gårding and
weak convergence argument are recorded independently of analytic inputs. -/
namespace LQG.Continuum.ReggeCheckerCrossLimit
open Lean Grind
theorem shared_offdiag (k p q : Rat) :
 k*(p-q)^2 = k*(p*p+q*q)-2*k*p*q := by grind
theorem smooth_aux_correction (R D w : Rat) (hw : D*w = -R) :
 2*R*w+D*w^2=R*w := by grind
theorem slope_bound (a b : Rat) :
 2*a*b ≤ a^2+b^2 := by
  have h : 0≤(a-b)^2 := OrderedRing.sq_nonneg
  grind
theorem compact_potential (k Q d v A : Rat) :
 A*((d-v*Q)^2-k^2*Q^2)=A*(d^2-2*v*Q*d+(v^2-k^2)*Q^2) := by grind
theorem cube_diagonal (a b z : Rat) (h : 0<a) (w : z*(a+b)=a*b) :
 z*(a+b)-a*b=0 := by grind
#print axioms smooth_aux_correction
end LQG.Continuum.ReggeCheckerCrossLimit
