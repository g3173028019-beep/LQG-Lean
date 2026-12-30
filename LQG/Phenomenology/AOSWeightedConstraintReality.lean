import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AOSWeightedConstraintReality

/-! Finite exact matrix-entry reality conditions for the source
extended AOS difference operator under diagonal reweighting. -/
section Field
variable {R : Type} [Field R]

/-- An unweighted Hermitian nonzero off-diagonal entry forces equal
weights at its two sites, if unchanged matrix action is symmetric in
the new diagonal norm. -/
theorem diagonal_weight_edge (w v t:R) (ht:t ≠ 0)
    (h:w*t=v*t) : w=v := by
  have hz : (w-v)*t=0 := by grind
  grind

/-- Exponential weight q≠1 cannot obey a unit first step at nonzero
initial weight. -/
theorem strict_weight_step (w q:R) (hw:w≠0) (hq:q≠1) :
    w*q≠w := by
  intro h
  have hz : w*(q-1)=0 := by grind
  grind

end Field
end LQG.Phenomenology.AOSWeightedConstraintReality
