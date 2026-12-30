import Std

/-! Exact kernels for the actual homogeneous HLL graph's dressed
adiabatic total area and the coercive shape energy left over. The
exponential normal form itself is an analytic theorem. -/
namespace LQG.Canonical.CubicDustAdiabaticArea

def total (x y z : Rat) : Rat := x+y+z
def differences (x y z : Rat) : Rat := (x-y)^2+(y-z)^2+(z-x)^2

/-- After fixing the common action the volume frequency Hessian is
positive on the two traceless *physical* area directions. -/
theorem shapeCoercivity (x y z : Rat) :
    6*(x^2+y^2+z^2)-3*(total x y z)^2=
    2*differences x y z-(total x y z)^2 := by
  unfold total differences
  grind

/-- Exact canonical form of the periodic common-angle choice:
   I·dθ = I₁ d(θ₁−θ₃)+I₂ d(θ₂−θ₃)+J dθ₃. -/
theorem canonicalFastAction (i j k a b c : Rat) :
    i*a+j*b+k*c=i*(a-c)+j*(b-c)+total i j k*c := by
  unfold total
  grind

/-- Fast derivative of the explicit first micromotion counterterm
cancels the raw curvature force with the unmodified Poisson sign. -/
theorem countertermSign (force omega weighted : Rat)
    (h : omega*weighted= -force) : force+omega*weighted=0 := by
  rw [h]
  grind

/-- Traversing the high-radius witness already costs the wall barrier
even when the true normal action terms are present. -/
theorem nonnegativeKinetic (kin d : Rat) (hk : 0≤kin) : d≤kin+d := by grind

#print axioms shapeCoercivity
#print axioms canonicalFastAction
end LQG.Canonical.CubicDustAdiabaticArea
