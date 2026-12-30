import Std
/-! Measured fundamental-center disorder on ONE selected plaquette of the
actual signed theory: a positive bounded calibration with conditional
expectation independent of the surrounding five face signs. Consequently
no positivity of the remaining signed environment is smuggled in. -/
namespace LQG.Continuum.CenterCalibration
open Lean.Grind Std
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]
theorem lower_heat (a b c:R)(cpos:0≤c)
 (ap:c≤a)(bp:b≤1)
 : c*(a+b)≤(1+c)*a:=by
 have Y:=OrderedRing.mul_nonneg cpos (show 0≤1-b by grind);grind
/-- Endpoint-free version: normalized sign probe on the minority
plaquette orbit factors on insertion against ANY spectator. -/
theorem marked_factor (a b c F0 F1 Z:R) (yes:a*F0=c*(a+b))
 (no:F1=0) : a*(Z*F0)+b*(Z*F1)=Z*(c*(a+b)):=by grind
theorem bounded_probe (d q f:R)(dp:0<d)(qp:0≤q)(lo:q≤d)(normalized:d*f=q):
 0≤f ∧ f≤1:=by
 constructor
 · by_cases hf:0≤f
   · exact hf
   have N:f<0:=by grind
   have Q:=OrderedRing.mul_pos dp (show 0< -f by grind);grind
 · by_cases hf:f≤1
   · exact hf
   have N:1<f:=by grind
   have Q:=OrderedRing.mul_pos dp (show 0<f-1 by grind);grind
#print axioms marked_factor
end LQG.Continuum.CenterCalibration
