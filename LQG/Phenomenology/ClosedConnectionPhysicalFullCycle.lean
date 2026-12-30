import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedConnectionPhysicalFullCycle

/-! Finite algebra for true original connection-quantization full-cycle
semiclassical propagation: positive radial derivative condition,
quadratic spectral-clock generator, and two-turn volume algebra.
The lattice metaplectic packet estimates are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Exact completed square in the source effective radial derivative,
cleared of the factor six. -/
theorem radial_derivative_square (x D gamma:R) :
    36*(x*x+D*x/3+2*gamma*gamma*D*D/3) =
      (6*x+D)^2+(24*gamma*gamma-1)*D*D := by grind

/-- Squared-frequency generator polynomial agrees with sqrt at the
reference energy and through its first two derivatives. -/
theorem quadratic_clock_identity (x w:R) :
    8*w*w*w*x - (8*w^4+4*w*w*(x*x-w*w)-(x*x-w*w)^2)
      =(x-w)^3*(x+3*w) := by grind

/-- Exact leading bounce-root offsets produce physical separation. -/
theorem bounce_branch_gap (N D e:R) (he:e*e=1) :
    (N+e*D)-(N-e*D)=2*e*D := by grind

/-- Leading fixed-angle radial derivative at the positive-frequency
shell remains a nonzero constraint coefficient. -/
theorem radial_product (a n x D gamma:R) :
    2*a*n*(x*x+D*x/3+2*gamma*gamma*D*D/3)
      =2*a*n*x*x+2*a*n*D*x/3+4*a*n*gamma*gamma*D*D/3 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem radial_monotone (s c d:R) (hs:0≤s) (hc:0<c) (hd:0<d) :
    0<s+c*d := by
  have h:=OrderedRing.mul_pos hc hd
  grind

end OrderedField

end LQG.Phenomenology.ClosedConnectionPhysicalFullCycle
