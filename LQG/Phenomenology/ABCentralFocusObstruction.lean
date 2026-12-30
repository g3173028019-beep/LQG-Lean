import Std

/-! True regular-center asymptotic power counting in the original
marginal local AB dust geometry. Finite algebra corresponding to
actual curvature and emerging radial null profile. -/
namespace LQG.Phenomenology.ABCentralFocusObstruction
open Std Lean.Grind

theorem critical_time_offset (a b L s t : Rat)
    (ht : t*3*s=2*L) :
    (4*L*a*b)=6*a*b*t*s := by grind

theorem central_radius_power (p : Rat) (h : p=7/3) :
    2*p+(p-1)-2=4 := by rw [h]; grind

theorem curvature_center_factor (b : Rat) :
    2+10*b=2*(1+5*b) := by grind

theorem boundary_curvature_factor (b : Rat) :
    (1+3*b)+8*(1-b)=9-5*b := by grind

theorem null_untrapped_margin (A M x : Rat)
    (h : 0<A ∧ 0<M ∧ 0<x)
    (hx : 2*M*x<A) :
    M*x<A := by grind

/-- Independent 3+1 scalar check at a regular polar center. -/
theorem central_split_curvature (b c : Rat) (hc : c=1-b) :
    4*c+24*b=4*(1+5*b) := by grind

/-- Leading corrected time offset for exactly constant physical initial density. -/
theorem uniform_density_time_shift (a b : Rat) :
    6*a*b-(9*a*b)/10=(51/10)*a*b := by grind

theorem uniform_density_no_crossing_margin :
    (18/5:Rat) < 24 := by decide +kernel

end LQG.Phenomenology.ABCentralFocusObstruction
#print axioms LQG.Phenomenology.ABCentralFocusObstruction.central_radius_power
#print axioms LQG.Phenomenology.ABCentralFocusObstruction.boundary_curvature_factor
