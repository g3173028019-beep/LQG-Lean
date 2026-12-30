import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedConnectionPhysicalTimingReadout

/-! Finite actual clock and two-recollapse timing normalizations.
The true bounded holonomy readout and spectral-measure concentration
are analytical in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Midpoint of alternating clock intervals versus actual second
recollapse. -/
theorem recollapse_nominal_offset (t plus minus:R) :
    (t+plus+minus)-(t+2*minus)=plus-minus := by grind

/-- Third nominal interval has the opposite time offset. -/
theorem next_recollapse_offset (t plus minus:R) :
    (t+plus+minus)-(t+2*plus)=minus-plus := by grind

/-- Consecutive recollapse slopes have opposite signs, hence the two
nominal offsets yield the same holonomy readout sign. -/
theorem opposite_slope_readout (A C:R) :
    C*(-A)=(-C)*A := by grind

theorem frequency_time_exponent_normalization :
    (1:Rat)/2+1/3=5/6 := by decide +kernel

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem actual_timing_signal_nonzero (A C:R)
    (hA:0<A) (hC:0<C) :
    -C*A<0 := by
  have h:=OrderedRing.mul_pos hC hA
  grind

end OrderedField

end LQG.Phenomenology.ClosedConnectionPhysicalTimingReadout
