import LQG.Kinematics.KSQSDRegularSignedMixed

/-! True mixed singlet map phases and limiting real
Heron end geometry at the equal spin target. -/
namespace LQG.Kinematics.KSQSDRegularTopToTop
open Lean.Grind

/-- Exact spin-pair projector weight factor in its common
pair-cut variable r, v = large-small nonnegative. -/
theorem pair_weight_factor (a b r:Rat) :
    2*((a+1)*b+(r*(r+1)-a*(a+1)-b*(b+1))/2)
        =(r+(b-a))*(r-(b-a)+1):=by grind

/-- Diagonal C singlet map retains one global sign. The
actual cross multiplier in the common pair cut cannot
change sign, because D_pair ≤ a*b. -/
theorem cross_sign (a b p:Rat) (ha:0<a) (h:p≤a*b):
    p-a*(b+1)<0:=by grind

/-- True equal-spin Heron continuum maximum solves
4s²-3r²=0; its central pair dot equals -s²/3. -/
theorem regular_pair_dot (s r:Rat) (h:3*r*r=4*s*s) :
    (r*r-2*s*s)/2=-(s*s)/3:=by grind

/-- Positive regular equal-face Gram principal eigenvalue
product matches the calibrated true cubic volume square. -/
theorem regular_gram_det (s:Rat) :
    (4*s*s/3)*(4*s*s/3)*(s*s/3)=16*s*s*s*s*s*s/27:=by grind

end LQG.Kinematics.KSQSDRegularTopToTop

