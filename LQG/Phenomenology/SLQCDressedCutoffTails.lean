import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedCutoffTails

/-!
Finite endpoint expansion and cutoff normalization identities.
The actual physical spectral rows and their prior error estimates come from
existing SolvableClockWDWPacketSampling and TravelingPackets results;
the new tail and dressed-metric cutoff limits are analytical in the note.
-/

section Field
variable {R : Type} [Field R]

/-- Difference between the shifted squared denominators which produces
    the s-dependent cubic endpoint term. -/
theorem shifted_square_difference (L s : R) :
    (L+s)*(L+s)-(L-s)*(L-s)=4*L*s := by grind

/-- Gamma derivative cancels between the two opposite traveling rows. -/
theorem gamma_derivative_cancellation (f df z : R) :
    2*(z*f+df)+2*(-z*f+df)=4*df := by grind

/-- Exact coefficient of the doubled traveling-wave endpoint combination,
    keeping the imaginary-unit relation explicit. -/
theorem cubic_tail_coefficient (I s f df : R) (hi : I*I=(-1:R)) :
    (-2*I)*(4*s*f-4*I*df)=-8*(I*s*f+df) := by grind

/-- Source smooth cutoff times a^4; denominator-cleared expression. -/
theorem cutoff_weighted_fourth_cleared (F den A4 a4 : R)
    (h : F*den=A4) :
    F*a4*den=A4*a4 := by grind

end Field

/-- Exponent in the known physical tail versus inverse-H weighted tail. -/
theorem ordinary_tail_survival_exponents : (6:Int)-1=5 := by decide +kernel

theorem inverse_weighted_tail_survival_exponents : (3:Int)-1=2 := by decide +kernel

/-- Square of the normalized cubic coefficient magnitude's numerical factor. -/
theorem cubic_coefficient_square : (8:Rat)*8=64 := by decide +kernel

end LQG.Phenomenology.SLQCDressedCutoffTails
