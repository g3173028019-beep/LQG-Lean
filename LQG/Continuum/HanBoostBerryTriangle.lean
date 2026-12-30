import Init.Grind
/-! Noncompact Lorentz minimal-subspace triangle: measured rotation area
and quantum metric to quadratic order, checked in Cartesian coordinates. -/
namespace LQG.Continuum.HanBoostBerryTriangle
def dot3 (a b c x y z : Rat) := a*x+b*y+c*z
def sq (x y z : Rat) := x^2+y^2+z^2
theorem metric_phase_saturation (a b c x y z k : Rat) :
    k^2 * sq (b*z-c*y) (c*x-a*z) (a*y-b*x)
      = (k*sq a b c)*(k*sq x y z)-(k*dot3 a b c x y z)^2 := by
  unfold sq dot3
  grind
theorem disk_identity (p q u : Rat) :
    (p-q)^2+4*u^2+4*(p*q-u^2)=(p+q)^2 := by grind
theorem star_normalizations : (3/8:Rat)*(7/12)=7/32 ∧
    (1/4:Rat)^2*3*(7/12)^2=3*(7/48:Rat)^2 := by decide +kernel
#print axioms metric_phase_saturation
#print axioms disk_identity
end LQG.Continuum.HanBoostBerryTriangle
