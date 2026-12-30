import Std

/-! Exact integer Bessel ladder calibration of the original compressed
small-offset density. These identities are the finite algebra after
summing the odd negative orders; they do not assume the signed density
or the scalar clock has any discrete positive levels. -/
namespace LQG.Phenomenology.ThiemannPhysicalDensityPortCalibration
open Std Lean.Grind

/-- t=1+g. Multiply the subtracted negative-ladder identity by 16 t². -/
theorem positive_port_square (g t : Rat) (ht : t=1+g) :
    t^2*(9*g^2+2*g+1) - 2*g^3*(t+1) - 4*g^2*(t^2+1)
      - g*(t+1)*(3*t^2-4*t+3)=1 := by rw [ht]; grind

/-- First outer site is exactly dark to the singular density port. -/
theorem first_site_dark (g t : Rat) (ht : t=1+g) :
    2*g*t^2-g*(g*(t+1)+(t^2+1))=0 := by rw [ht]; grind

theorem next_site_throughput (g t : Rat) (ht : t=1+g) :
    t^4 - 2*g^3*(t+1)+4*g^2*(t^2+1)-g*(t+1)*(3*t^2-4*t+3)
      =1+8*g^2 := by rw [ht]; grind

/-- Static shift from the sole remaining outer defect, not just c₀a². -/
theorem shifted_center (g a c rem : Rat) (hc : c=(g-1)/2) :
    (1-3*g)/2*a^2-a*(-c+(1+g)*a/2+rem)
      = a*c-2*g*a^2-a*rem := by grind

/-- A negative pole at x=−s² on the critical scale solves
s²+2s+d=0 with residue s/(1+s). -/
theorem critical_pole (s d : Rat) (h : s^2+2*s+d=0) :
    (1+s)^2=1-d := by grind

theorem benchmark_prob (g : Rat) (hg : g=(19/80)^2) :
    (82/100 : Rat)<(1+8*g^2)/(1+g)^4 ∧
    (24/100 : Rat)<1/(4*(1+8*g^2)) ∧
    (78/100 : Rat)<1/((1+g)^2*(9*g^2+2*g+1)) := by
  rw [hg]; decide +kernel

end LQG.Phenomenology.ThiemannPhysicalDensityPortCalibration
#print axioms LQG.Phenomenology.ThiemannPhysicalDensityPortCalibration.positive_port_square
#print axioms LQG.Phenomenology.ThiemannPhysicalDensityPortCalibration.benchmark_prob
