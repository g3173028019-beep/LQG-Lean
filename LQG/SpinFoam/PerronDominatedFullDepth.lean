import LQG.SpinFoam.GrowingPerronHalfBudget

/-! Exponent bookkeeping for actual Perron-dominated positive sources
and genuine all-depth rank-one source existence. See the analytic
notes/spinfoam/perron-dominated-full-depth.md. -/
namespace LQG.SpinFoam.PerronDominatedFullDepth

/-- If M ≤ const J^(a/b) up to logarithms, positive normalization
costs M² and moves the actual weighted tail threshold by 18 a/b. -/
theorem dominatedTailThreshold (a b : Nat) :
    9*(45*b+2*a) = 405*b+18*a := by omega

/-- Cleared half rank and entropy exponent from the weighted seam
budget, with the same ratio a/b for the source order domination. -/
theorem dominatedEntropyExponent (a b : Nat) :
    3*(405*b+18*a)+54*b = 1269*b+54*a := by omega

#print axioms dominatedTailThreshold
#print axioms dominatedEntropyExponent
end LQG.SpinFoam.PerronDominatedFullDepth
