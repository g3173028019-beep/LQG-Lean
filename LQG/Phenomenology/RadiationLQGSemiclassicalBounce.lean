import Std
/-! Exact coefficient identities for original radiation LQC packet
propagation across the holonomy bounce. The infinite operator
semiclassical norm theorem is analytical. -/
namespace LQG.Phenomenology.RadiationLQGSemiclassicalBounce
open Std Lean.Grind
variable {R : Type} [Field R]

theorem midpoint_bond (m h : R) :
    (m-h/2)*(m+h/2)=m*m-(h*h)/4 := by grind

theorem symmetric_diagonal_linear (s h a b : R) :
    (a+b*h)+(a-b*h)=2*a := by grind

theorem square_root_quadratic_remainder (z g : R) :
    8*g*g*g*(z-g)-4*g*g*(z*z-g*g)+(z*z-g*g)^2
      =(z-g)^3*(z+3*g) := by grind

theorem energy_difference_factor (z g : R) :
    z*z-g*g=(z-g)*(z+g) := by grind

theorem scaled_clock_speed :
    (4/3:Rat)/4=1/3 := by decide +kernel

theorem dispersion_turning_scale :
    (4/3:Rat)/2=2/3 := by decide +kernel

end LQG.Phenomenology.RadiationLQGSemiclassicalBounce
#print axioms LQG.Phenomenology.RadiationLQGSemiclassicalBounce.midpoint_bond
