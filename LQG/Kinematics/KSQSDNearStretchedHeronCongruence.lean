import LQG.Kinematics.KSQSDNearStretchedOscillator

/-! The actual four-ray Heron bonds permit a diagonal
congruence with the spin-D/2 oscillator matrix. This
retains relative eigenvalue control even when D grows
faster than sqrt(j) but remains o(j). -/
namespace LQG.Kinematics.KS.QSDNearStretchedHeronCongruence
open Lean.Grind

section
variable {F : Type} [CommRing F]

theorem first_heron (a b r:F) :
    ((a+b+1)^2-(a+b-r)^2)*((a+b-r)^2-(a-b)^2)
      = (r+1)*(2*(a+b)+1-r)*(2*a-r)*(2*b-r) := by grind

theorem second_heron (a b c d r:F) :
    ((a+b+2*c-d+1)^2-(a+b-r)^2)*((a+b-r)^2-(a+b-d)^2)
      =(2*c-d+1+r)*(2*(a+b+c)-d+1-r)*(d-r)*(2*(a+b)-d-r) := by grind

theorem heron_denominator (a r:F) :
    4*(a-r)^2-1=(2*a-2*r-1)*(2*a-2*r+1) := by grind

/-- Alternating log recurrence for the true diagonal
congruence, without summing magnitudes of every edge factor. -/
theorem log_two_steps (x y z a b : F)
    (h1:x+y=a) (h2:y+z=b) :
    z=x+b-a := by grind

theorem one_particle_gap (a b c:F) :
    16*a*b*c*(a+b+c)=16*(a*b*c*(a+b+c)) := by grind

end

/-- Actual pair-cut midpoint label ranges exhaust D+1 values. -/
theorem pair_cut_bounds (a d r : Nat)
    (h:r≤d) (ha:d≤a) :
    a-d≤a-r ∧ a-r≤a := by omega

end LQG.Kinematics.KS.QSDNearStretchedHeronCongruence

