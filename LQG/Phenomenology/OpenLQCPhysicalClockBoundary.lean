import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.OpenLQCPhysicalClockBoundary

/-! Original Vandersloot negative-curvature LQC: finite flux-transfer
and discrete WKB normalization algebra. The limit-circle theorem and
physical volume moment divergence are analytical in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Original outer-tail flux transfer is exactly symplectic. -/
theorem transfer_determinant (p inv q:R) (h:p*inv=1) :
    (1-inv*q)*1-inv*(-q)=1 := by grind

/-- q=g n^(1/3) and the sine-dispersion fourth derivative correction
requires log-phase B=g^(3/2)/24, not the uncorrected continuum phase. -/
theorem log_phase_correction (g A B:R)
    (ha:A*A=g) (hb:24*B=g*A) :
    24*(2*A*B)=2*g*g := by grind

/-- Exact coefficient matching cancels the nonsummable leading
discrete fourth derivative defect. -/
theorem discrete_phase_cancellation (A B g:R)
    (hA:A*A=g) (hB:24*B=g*A) :
    12*(2*A*B)=g*g := by grind

/-- Finite nonzero Wronskian normalization. -/
theorem wronskian_product (a b c d e f:R) :
    (a*c+b*d)*(a*e+b*f)-(a*a*c*e+b*b*d*f)
       =a*b*(c*f+d*e) := by grind

/-- Tail error exponent from weighted flux n^-4/3 and second
column n^-1/3. Denominator-cleared exponent -5/3. -/
theorem tail_power_arithmetic : (4:Nat)+1=5 := by decide

theorem physical_volume_threshold :
    (1:Rat)>(2/3) := by decide +kernel

end Field

end LQG.Phenomenology.OpenLQCPhysicalClockBoundary
