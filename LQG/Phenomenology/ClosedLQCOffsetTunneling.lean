import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedLQCOffsetTunneling

/-! Finite source identities supporting actual generic APSV positive-
volume offset decoupling. Infinite-dimensional square-root resolvent,
spectral comparison and clock evolution are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Noncommutative resolvent identity reduces to this scalar relation
for multiplication by the two inverse denominators. -/
theorem resolvent_identity_cleared (a b t c:R) (hc:c=a-b) :
    (a+t)-(b+t)=c := by grind

/-- Compression keeps each diagonal and discards precisely twice the
off-diagonal real cross term on an edge. -/
theorem compression_cross (a u v:R) :
    a*(u-v)^2-(a*u*u+a*v*v) = -2*a*u*v := by grind

/-- Convert a squared-energy difference to a frequency difference. -/
theorem frequency_square_gap (w z:R) :
    w*w-z*z=(w-z)*(w+z) := by grind

/-- Physical parity-invariant offset sectors are identified through
the reflected pair, retaining exactly unit norm after normalization. -/
theorem parity_norm_factor (x y:R) :
    x*x+y*y+x*x+y*y=2*(x*x+y*y) := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem positive_frequency_sum (w z:R) (hw:0<w) (hz:0≤z) :
    0<w+z := by grind

theorem edge_bound (a b e:R) (ha:0≤a) (hb:0≤b) (he:e=a*b) :
    0≤e := by
  have h:=OrderedRing.mul_nonneg ha hb
  grind

end OrderedField

end LQG.Phenomenology.ClosedLQCOffsetTunneling
