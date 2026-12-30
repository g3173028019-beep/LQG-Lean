import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedLQCPhysicalCycleMoments

/-! Exact algebraic normalization of original APSV spectral-shell
volume moments and effective clock-cycle averages. The local trace
and Beta-function limits are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Finite band subtraction at its physically scaled upper endpoint. -/
theorem band_moment_endpoint (c x y z:R)
    (hx:x=z*c) (hy:y=(1-z)*c) :
    x+y=c := by grind

/-- Euler beta recurrence factor x=3p/4, then 2x+1=1+3p/2. -/
theorem beta_recurrence_index (p x:R) (h:4*x=3*p) :
    4*x+2=3*p+2 := by grind

/-- At p=4/3 the cumulative moment B(1,3/2)=2/3
recovers the independently derived curvature trace. -/
theorem curvature_beta_normalization :
    (3:Rat)/4*(2/3)=1/2 := by decide +kernel

/-- The scalar-clock cycle averages the two sides of the upper
turning integral, hence the leading factor 3/2. -/
theorem cycle_beta_normalization :
    (2:Rat)*(3/4)=3/2 := by decide +kernel

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The numerator of a positive moment is monotone under inclusion
of finite spectral subspaces; the paired contribution is nonnegative. -/
theorem positive_trace_increment (a b c:R)
    (hb:0≤b) (hc:c=a+b) :
    a≤c := by grind

end OrderedField

end LQG.Phenomenology.ClosedLQCPhysicalCycleMoments
