import Init.Grind
/-! True stationary quartic increment of the soft squared-edge row
and the signed circular-occupation level matching it detects. -/
namespace LQG.Continuum.ReggeGowdyChargeSector
theorem stationary_excess (K y f : Rat) (hy : K*y= -f) :
 2*K*(K*y*y/2+f*y)= -(f*f) := by grind
theorem squared_charge (C j p : Rat) (hc : j=C*p) :
 j^2=C^2*p^2 := by grind
theorem balanced_two_frequencies (m p q : Int) :
 m*(p+2*q)-(2*m)*q=m*p := by grind
theorem cubic_alias (n : Int) : (3*n)*1=3*n := by grind
#print axioms stationary_excess
end LQG.Continuum.ReggeGowdyChargeSector
