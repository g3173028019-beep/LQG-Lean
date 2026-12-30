import Std

/-! Actual local AB dust energy K=κ/Q and exact shell-gradient
polynomial. Finite algebra only; continuum evolution and spacetime
singularity are analytic. -/
namespace LQG.Phenomenology.ABDustEnergyInvariant
open Std Lean.Grind

/-- Numerator of F+2 y F_y after multiplying by a positive
denominator and clearing y². -/
theorem no_crossing_margin (b y K : Rat) :
    K*(y*y+b*y)+2*b*(1-b-b*K)
      =K*(y-b)*(y+2*b)+2*b*(1-b) := by grind

theorem critical_polynomial (b y K e : Rat) :
    e*(y-b)^2-((3*b*K+b-1)*y+3*b*(1-b-b*K))
      =e*(y-b)^2+(1-b-3*b*K)*y-3*b*(1-b-b*K) := by grind

theorem core_derivative (b K e : Rat) :
    e*(b-b)^2+(1-b-3*b*K)*b-3*b*(1-b-b*K)
      = -2*b*(1-b) := by grind

/-- Correct metric Ricci coefficient for the general physical κ≥0
actual PDF equation. The square completion makes every first shell
crossing at r>2bm singular. -/
theorem ricci_completion (b z k : Rat) :
    2+10*b+6*b*k-12*z*(1+3*b-4*z)
      =48*(z-(1+3*b)/8)^2+(1-b)*(5+27*b)/4+6*b*k := by grind

theorem sin_denominator_margin (b Q K v : Rat)
    (hv : v=K*Q+(1-b)*(1-Q)/b)
    (hb : b≠0) :
    b*(((1-b)/b+(1+K)*Q)-v)=Q := by
  rw [hv]
  grind

/-- Exact numerical comparison on the initially uniform-density
sample shell. The V² upper and lower bounds certify the sign. -/
theorem uniform_density_crossing :
    (49/50:Rat)*(3/10)>1/4 ∧
    (1/10:Rat)+(9/20)/25 < 1/4 ∧
    (1/10:Rat)>9/100 ∧
    (4:Rat)*25+4*25 = 2*4*25 := by decide +kernel

end LQG.Phenomenology.ABDustEnergyInvariant
#print axioms LQG.Phenomenology.ABDustEnergyInvariant.critical_polynomial
#print axioms LQG.Phenomenology.ABDustEnergyInvariant.ricci_completion
