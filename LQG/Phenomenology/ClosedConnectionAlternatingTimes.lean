import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedConnectionAlternatingTimes

/-! Original connection prescription alternating bounce timing.
Finite identities isolate the physical sign difference and the endpoint
finite-part normalization. Moving endpoint integrals are analytic. -/

section Field
variable {R : Type} [Field R]

theorem sine_bracket_difference (D w:R) :
    (D+w)^2-(D-w)^2=4*D*w := by grind

theorem two_clock_factors (D w X Y:R)
    (hx:X=1-(D+w)^2) (hy:Y=1-(D-w)^2) :
    Y-X=4*D*w := by grind

theorem endpoint_power_sign :
    (2:Int)-3= -1 ∧ (5:Int)-3=2 := by decide +kernel

theorem proper_scalar_coefficient :
    (3:Rat)/2*(2/3)=1 := by decide +kernel

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem opposite_timing_signs (s p c d:R)
    (hc:0<c) (hd:0<d) (hs:s=-c) (hp:p=d) :
    s<0 ∧ 0<p := by
  constructor <;> grind

end OrderedField

end LQG.Phenomenology.ClosedConnectionAlternatingTimes
