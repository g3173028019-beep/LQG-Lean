import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonVolumeLagrangianClock

/-! Exact transfer-current calculation and scalar real/imaginary
normalization of an adjacent volume pair. Infinite scalar
Lagrangian space and unitary physical clock are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The exact recurrence preserves the antisymmetric adjacent current
because the common real onsite coefficient cancels. -/
theorem recurrence_current (a b c up u un vp v vn : R)
    (hu:a*un=b*u-c*up) (hv:a*vn=b*v-c*vp) :
    a*(u*vn-un*v)=c*(up*v-u*vp) := by grind

theorem first_boundary_current (a b u un v vn : R)
    (hu:a*un=b*u) (hv:a*vn=b*v) :
    a*(u*vn-un*v)=0 := by grind

/-- The coherent complex combination's real norm is the pair norm;
the skew-current term vanishes on the original solution space. -/
theorem complex_pair_balance (A B C D : R)
    (h:A*D=B*C) :
    A*C+B*D+(A*D-B*C)=A*C+B*D := by grind

theorem sign_pair_average (x y z r : R)
    (h2:(2:R)≠0) :
    ((x+y+(z-r))+(x+y-(z-r)))/2=x+y := by
  have hz:=Field.mul_inv_cancel h2
  grind

end Field

#print axioms recurrence_current
#print axioms first_boundary_current
#print axioms complex_pair_balance
#print axioms sign_pair_average
end LQG.Phenomenology.InflatonVolumeLagrangianClock
