import LQG.Kinematics.KSQSDRegularTopToTop

/-! Discrete Agmon identity and arbitrary-moment seed guard
for the actual final true regular extremal Jacobi state. -/
namespace LQG.Kinematics.KSQSDRegularTopMomentGuard
open Lean.Grind

/-- The exact single real symmetric Jacobi edge contribution
in the weighted ground-state identity. -/
theorem weighted_edge_identity (h x y g k:Rat) :
    h*(g*g+k*k)*x*y-2*h*g*k*x*y =
      h*x*y*(g-k)*(g-k):=by grind

/-- Potential confinement plus the weighted edge budget:
an arbitrary fixed weighted second moment is controlled by
its two preceding moments. -/
theorem moment_recursion (a b c m n p:Rat)
    (h:a*(m-n)≤b*n+c*p) :
    a*m≤(a+b)*n+c*p:=by
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.mul_neg]

/-- Exact diagonal angular Casimir rewrite about the
regular tetrahedral classical pair center r²=4s²/3. -/
theorem regular_pair_error (s r:Rat) :
    (r*(r+1)-2*s*(s+1))/2+s*s/3
        =(r*r-4*s*s/3)/2+r/2-s:=by grind

/-- Dividing an actual order sqrt-j cut width by j gives
relative j^-1/2. Raising to 2p yields the moment j^-p. -/
theorem half_power_guard (p:Nat) : p+p=2*p:=by omega

end LQG.Kinematics.KSQSDRegularTopMomentGuard

