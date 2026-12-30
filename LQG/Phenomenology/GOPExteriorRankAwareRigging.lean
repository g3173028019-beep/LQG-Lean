import Std
/-! Finite positive weight and spectral-window normalization algebra
for the original GOP all-exterior sector. Infinite rigging-limit
arguments are analytical. -/
namespace LQG.Phenomenology.GOPExteriorRankAwareRigging
open Std Lean.Grind
variable {R : Type} [Field R]

theorem mass_multiplication_pairing (m u v w : R) :
    w*(m*u)*v=w*u*(m*v) := by grind

theorem rank_window_two_sides (d : Rat) :
    d-(-d)=2*d := by grind

theorem rank_weight_square (a b t : R) :
    (a*t)^2+(b*t)^2=(a*a+b*b)*t*t := by grind

theorem shifted_mass_interval (m d : R) :
    (m+d)-(m-d)=2*d := by grind

end LQG.Phenomenology.GOPExteriorRankAwareRigging
#print axioms LQG.Phenomenology.GOPExteriorRankAwareRigging.mass_multiplication_pairing
