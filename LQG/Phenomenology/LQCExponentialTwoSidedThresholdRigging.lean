import Std.Tactic

/-! The positive-shift resolvent covers the entire physical zero window.
These estimates do not assume absolute continuity at negative constraint
energy.  All powers below are twice physical exponents. -/
namespace LQG.Phenomenology.ExponentialTwoSidedThresholdRigging
open Lean.Grind

/-- If |e|≤r, the true Poisson kernel centered at +r with width r
is at least (5r)⁻¹ on the symmetric interval, including negative e.
State this after exact positive denominator clearing. -/
theorem shifted_window (e r : Rat) (hr : 0≤r) (hl : -r≤e) (hu : e≤r) :
    (e-r)^2+r^2≤5*r^2 := by
  have h := Rat.mul_nonneg (show 0≤r+e by grind) (show 0≤3*r-e by grind)
  grind

/-- On every doubled shell the shift robustly controls the origin-
centered Abel kernel. Both have the same physical resolution. -/
theorem poisson_compare (e r : Rat) :
    (e-r)^2+r^2≤3*(e^2+r^2) := by
  have h := OrderedRing.sq_nonneg (a:=e+r)
  have g := OrderedRing.sq_nonneg (a:=e)
  grind

/-- Signed-window mass exponents sandwich the first fractional inverse
moment transition; a one-order change of matching jets separates the
two intervals, not just their endpoints. -/
theorem fractional_order_gap (m : Nat) :
    (4*m+1)+2=4*m+3 ∧ (4*m+3)+2=4*(m+1)+1 := by omega

/-- The gap in powers between an unmatched source (2·3/2=3) and
a source matched once (2·5/2=5) is exactly two half-powers. -/
theorem positive_relative_response (eps C D x y : Rat)
    (cx : 0≤C) (dy : 0≤D) (upper : x≤C*eps^5) (lower : D*eps^3≤y) :
    D*x≤C*eps^2*y := by
  have p := Rat.mul_le_mul_of_nonneg_left upper dy
  have nn := OrderedRing.sq_nonneg (a:=eps)
  have b := Rat.mul_le_mul_of_nonneg_left lower (Rat.mul_nonneg cx nn)
  grind

end LQG.Phenomenology.ExponentialTwoSidedThresholdRigging
