import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockSqrtDomain

/-!
Finite identities for the original scalar-clock square-root anticommutator.
The actual Jost spectral transform and unbounded-domain statements are
analytical in the separately recorded note.
-/

section Field
variable {R : Type} [Field R]

/-- Difference of the upper endpoint of the outer vertex and the lower
    endpoint of the inner vertex; c is deficit complement, w band width. -/
theorem band_overlap_endpoint_margin (r b Delta c w : R) :
    (r-(b+Delta)*c)-(r-b*(c+w)) = b*w-Delta*c := by grind

/-- Other endpoints give the other overlap margin. -/
theorem other_band_overlap_endpoint_margin (r b Delta c w : R) :
    (r-b*c)-(r-(b+Delta)*(c+w)) = b*w+Delta*(c+w) := by grind

/-- Exact one-row Wronskian propagation for constant nearest-neighbor hopping:
    each sequence satisfies its same second-order affine recurrence. -/
theorem wronskian_recurrence (u0 u1 v0 v1 z : R) :
    u1*(z*v1-v0)-(z*u1-u0)*v1=u0*v1-u1*v0 := by grind

/-- Two-point cyclic generation: solving the row recurrence for its
    opposite neighbor preserves precisely the displayed initial data. -/
theorem recurrence_opposite_neighbor (u0 u1 z : R) :
    z*u1-(z*u1-u0)=u0 := by grind

/-- Summation-by-parts summand of oscillatory geometric tails. -/
theorem abel_single_edge (z w0 w1 : R) :
    w0-z*w1=(w0-w1)+(1-z)*w1 := by grind

/-- Shift-position commutator amplitude is a one-step difference. -/
theorem position_shift_commutator (n d p : R) :
    n*p-(n+d)*p=-d*p := by grind

/-- The anticommutator's finite-form pairing and operator domain are distinct;
    this identity is only the scalar algebra of its two terms. -/
theorem scalar_anticommutator (a b : R) :
    a*b+b*a=2*a*b := by grind

end Field

/-- Illustrative overlapping normalized bands for two adjacent radial vertices. -/
theorem overlap_positive_example :
    (100:Rat)*(1/4)-1*(1-1/10)>0 := by decide +kernel

/-- Squared derivative singularity has exponent -1 at the energy diagonal. -/
theorem square_root_derivative_squared_exponent :
    (2:Rat)*(1/2-1)= -1 := by decide +kernel

/-- Adding one power of gradient moves the cusp derivative to exponent +1/2. -/
theorem repaired_cusp_derivative_exponent :
    (1:Rat)+1/2-1=1/2 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockSqrtDomain
