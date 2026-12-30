import Std

/-! Finite exact algebra for the original symmetric LQC polymerized
vacuum minimum-radius metric, physical clock test and no-shell gluing. -/
namespace LQG.Phenomenology.GieselSymmetricVacuumClockCaustic
open Std Lean.Grind

theorem min_radius_metric_numerator (r rs a : Rat)
    (hr : r^3=a*a*rs) :
    r^4-rs*r^3+a*a*rs*rs=r^4 := by grind

theorem inside_branch_clock_numerator (r rs a : Rat)
    (hr : 0<rs) (h : r^3<a*a*rs) :
    rs*r^3-a*a*rs*rs<0 := by
  have hpos : 0 < a*a*rs-r^3 := by grind
  have hm := OrderedRing.mul_pos hr hpos
  grind

theorem normal_jump (r : Rat) (hr : 0<r) :
    r-(-r)=2*r ∧ 0<2*r := by grind

theorem expansion_radial_power (z a : Rat) :
    (9*z*z+4*a*a)-18*z*z=4*a*a-9*z*z := by grind

theorem conserved_mass_branch (r M a b : Rat)
    (hr : r^3<a*a*M)
    (hb : b=r^3) :
    b<a*a*M := by grind

end LQG.Phenomenology.GieselSymmetricVacuumClockCaustic
#print axioms LQG.Phenomenology.GieselSymmetricVacuumClockCaustic.min_radius_metric_numerator
#print axioms LQG.Phenomenology.GieselSymmetricVacuumClockCaustic.normal_jump
