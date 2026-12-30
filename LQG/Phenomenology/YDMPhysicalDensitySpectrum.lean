import Std

/-! Exact mLQC-II density cap on the actual integer arm. Gauge the
nearest bonds by (-1)^n; all weights are nonnegative. These are the
ground-state row sums, not a replacement of the original density by its
classical symbol. -/
namespace LQG.Phenomenology.YDMPhysicalDensitySpectrum
open Std Lean.Grind

theorem bulk_ground_sum (g n : Rat) :
    (2+3*g/2)*n+(1+g)*(n-1/2)+(1+g)*(n+1/2)
      +g*(n-1)/4+g*(n+1)/4=4*(1+g)*n := by grind
theorem first_ground_defect (g : Rat) :
    4*(1+g)-((2+3*g/2)+(1+g)*(3/2)+g*2/4)=(1+g)/2 := by grind
theorem second_ground_defect (g : Rat) :
    8*(1+g)-((2+3*g/2)*2+(1+g)*(3/2)+(1+g)*(5/2)+g*3/4)=g/4 := by grind
theorem midpoint_ratio (x n d : Rat) (h : x*x=n*(n+d)) :
    (n+d/2)^2-x*x=d*d/4 := by grind

theorem ground_transform_pair (u v a b : Rat) :
    u*v*(a-b)^2+2*u*v*a*b=u*v*(a*a+b*b) := by grind

theorem monotone_symbol (g c d : Rat) :
    (1-c)*(2+g-g*c)-(1-d)*(2+g-g*d)
      =(d-c)*(2+2*g-g*(c+d)) := by grind
theorem positive_factor (g c d : Rat) (hg : 0≤g) (hc : c≤1) (hd : d≤1) :
    0<2+2*g-g*(c+d) := by
  have hh : 0≤2-c-d := by grind
  have hhh := Rat.mul_nonneg hg hh
  grind

end LQG.Phenomenology.YDMPhysicalDensitySpectrum
#print axioms LQG.Phenomenology.YDMPhysicalDensitySpectrum.first_ground_defect
#print axioms LQG.Phenomenology.YDMPhysicalDensitySpectrum.monotone_symbol
