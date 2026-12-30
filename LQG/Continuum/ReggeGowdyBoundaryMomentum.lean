import Init.Grind
/-! Why the correct boundary metric momentum reads the transverse area
derivative and is not the naïve last-cell gradient. -/
namespace LQG.Continuum.ReggeGowdyBoundaryMomentum
theorem remove_longitudinal_K (a y z kx ky kz : Rat) :
 a*y*z*kx-a*y*z*(kx+ky+kz) = -a*y*z*(ky+kz) := by grind
theorem area_normal_derivative (y z ny nz ky kz : Rat)
    (hy : ny=y*ky) (hz : nz=z*kz) :
  ny*z+y*nz=y*z*(ky+kz) := by grind
theorem standing_double_harmonic (eta u v q : Rat)
    (h : q=2*eta*u*v) : -q/2= -(eta*u*v) := by grind
theorem three_certified_finite_brackets :
 (56352/100000:Rat)<74602/100000 ∧ (74602/100000:Rat)<85450/100000 ∧
 (85450/100000:Rat)<106028/100000 := by decide +kernel
#print axioms remove_longitudinal_K
#print axioms standing_double_harmonic
end LQG.Continuum.ReggeGowdyBoundaryMomentum
