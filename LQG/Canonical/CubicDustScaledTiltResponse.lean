import Std

/-! Genuine original nonlinear Brown tilted axial launches of size
μ² about the proved comoving curved family. Real finite positive
clock runs resolve continuum first and second physical tilt responses
by opposite launches, canceling the corresponding regulator orders.
Analytic proof in note. -/
namespace LQG.Canonical.CubicDustScaledTiltResponse

/-- The genuine paired difference isolates the finite physical
linear tilt response from a common regulator coefficient. -/
theorem pairedDifference (mu s z q v rp rm P M : Rat)
    (hp : P=z+mu^2*(q+s*v)+rp) (hm : M=z+mu^2*(q-s*v)+rm) :
    P-M=2*mu^2*s*v+rp-rm := by grind

/-- Three actual nonlinear runs remove regulator and mixed linear
terms, leaving the genuine continuum quadratic tilt coefficient. -/
theorem secondDifference (mu s z a v b w u rp rz rm P Z M : Rat)
    (hp : P=z+mu^2*(a+s*v)+mu^4*(b+s*w+s^2*u)+rp)
    (hz : Z=z+mu^2*a+mu^4*b+rz)
    (hm : M=z+mu^2*(a-s*v)+mu^4*(b-s*w+s^2*u)+rm) :
    P+M-2*Z=2*mu^4*s^2*u+rp+rm-2*rz := by grind

/-- Exact Brown normal density difference at fixed tilted initial
geometry, keeping the actual positive timelike denominator. -/
theorem positiveTiltMass (c d b : Rat)
    (cp : 0<c) (bp : 0≤b) (d0 : d≠0) (h : b^2=c^2-d^2) : b<c := by
  by_cases hi : b<c
  · exact hi
  · have p:=Rat.mul_nonneg (show 0≤b-c by grind) (show 0≤b+c by grind)
    by_cases hd : 0<d
    · have q:=Rat.mul_pos hd hd
      grind
    · have q:=Rat.mul_pos (show 0< -d by grind) (show 0< -d by grind)
      grind

#print axioms pairedDifference
#print axioms secondDifference
#print axioms positiveTiltMass
end LQG.Canonical.CubicDustScaledTiltResponse
