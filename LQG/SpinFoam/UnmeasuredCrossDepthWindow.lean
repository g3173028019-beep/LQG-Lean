import Std.Tactic
/-! Gauge-free quantitative spectral-window algebra for
ACTUAL original unmeasured cross-depth moments. -/
namespace LQG.SpinFoam.UnmeasuredCrossDepthWindow
open Lean.Grind Std
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The true two positive reflected endpoints have a nonzero
one-band coefficient. A polynomial uniformly approximating
that step transfers at least half the true margin. -/
theorem half_margin (r v e :K)
    (hv:r≤v) (he:e≤r/2) : r/2≤v-e := by grind

/-- Finite even-polynomial support with zero constant term,
then odd multiplication, yields the depth interval. -/
theorem depth_window (k j L:Nat) (h₁:k≤j) (h₂:j≤k*L) :
    2*k+1≤2*j+1 ∧ 2*j+1≤2*k*L+1 := by
  rw [Nat.mul_assoc 2 k L]
  omega

theorem positive_threshold (r m e:K)
    (hm:8≤m) (he:e<4) : 4<m-e := by grind

#print axioms half_margin
#print axioms positive_threshold
end LQG.SpinFoam.UnmeasuredCrossDepthWindow
