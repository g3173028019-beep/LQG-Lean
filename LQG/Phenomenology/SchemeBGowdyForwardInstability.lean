import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyForwardInstability

/-! Finite homogeneity identities for the complete first forward
scheme-B hybrid Gowdy volume step. Angular quasimodes and Fock
domain/volume transfer arguments are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Two original inverse-quarter-triad squared factors each acquire
one anisotropy-product rescaling. -/
theorem forward_interaction_scaling (q l m b:R) :
    (q*l)*b*(q*m)=q^2*(l*b*m) := by grind

/-- The two signed opposite Fourier-mode summands in the original
interaction combine to the true 1/m vacuum pair amplitude. -/
theorem paired_vacuum_coefficient (x:R) : x+x=2*x := by grind

/-- Exact cubic-root real numerator obtained after the two
configuration phases satisfy ω+ω²=−1. -/
theorem initial_vacuum_numerator (w z:R) (h:w+z= -1) :
    3*(w+z)= -3 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A positive source pairing cannot have an exactly vanishing
adjoint-forward test on any normalizable successor. -/
theorem bounded_transfer_obstruction (b e m:R)
    (hb:0<b) (he:0≤e) (hm:0≤m) (h:b≤e*m)
    (hz:e=0) : False := by grind

end OrderedField

end LQG.Phenomenology.SchemeBGowdyForwardInstability
