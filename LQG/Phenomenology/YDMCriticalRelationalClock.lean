import Std

/-! Finite positive Bessel lower envelopes and calibrated critical
relational volume interference. The actual projection/evolution limit
is established analytically in the companion article. -/
namespace LQG.Phenomenology.YDMCriticalRelationalClock
open Std Lean.Grind

theorem half_integer_cycle (u : Rat) : u+2-u=2 := by grind

theorem j2_lower_coeff (x : Rat) :
    (x*x/8)*(1-x*x/12)=x*x/8-x^4/96 := by grind
theorem j4_lower_coeff (x : Rat) :
    (x^4/384)*(1-x*x/20)=x^4/384-x^6/7680 := by grind

theorem lower_product (x : Rat) :
    (1-x*x/12)*(1-x*x/20)=1-(2/15)*x*x+x^4/240 := by grind

/-- Exact integrated polynomial for r^5 times the two first alternating
Bessel lower envelopes, r in [0,3]. sqrt(2)>7/5 is used afterwards. -/
theorem window_integral :
    ((3:Rat)^6/6-(2/15)*3^8/8+3^10/2400)=29403/800 := by decide +kernel
theorem discriminating_window :
    (13/100:Rat) < 8*(7/5)*(29403/800)/3072 := by decide +kernel

theorem sqrt_margin (r : Rat) (h : r*r=2) (hp : 0≤r) : (7/5:Rat)<r := by
  by_cases hle : (7/5:Rat)<r
  · exact hle
  · have hl : r≤7/5 := by grind
    have hprod := OrderedRing.mul_nonneg (show 0≤7/5-r by grind) (show 0≤7/5+r by grind)
    grind

end LQG.Phenomenology.YDMCriticalRelationalClock
#print axioms LQG.Phenomenology.YDMCriticalRelationalClock.discriminating_window
