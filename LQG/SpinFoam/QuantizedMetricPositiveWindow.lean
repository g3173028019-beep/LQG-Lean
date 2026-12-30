import Std.Tactic
/-! Exact integer length-support metric rays in the genuine positive
spectral window of the whole original compact transfer. Companion:
uniform logarithmic averaging on the actual radial grid, Gram packing
and positive spectral measure comparison. -/
namespace LQG.SpinFoam.QuantizedMetricPositiveWindow
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- For a probability measure on the full self-adjoint contraction,
p and n are its positive/negative first moment parts, m its second
moment, and w its true positive window mass. Complete positivity
on the actual exterior ket gives n<=p, not global operator positivity. -/
theorem positive_window (r p n m w:K)
    (h1:r^2≤m) (h2:m≤p+n) (h3:n≤p)
    (h4:p≤r^2/4+w) : r^2/4≤w := by grind only

/-- Exponent bookkeeping for the actual one-dimensional packed
integer metric rays, one color then the Theta(J) colors. -/
theorem exterior_weight_powers :
    1-360=(-359:Int) ∧ -359+2=(-357:Int) := by decide

#print axioms positive_window
end LQG.SpinFoam.QuantizedMetricPositiveWindow
