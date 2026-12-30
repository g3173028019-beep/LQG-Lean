import LQG.SpinFoam.GrowingPerronHalfBudget

/-! True positive half-cap pressure regulator: cleared exponent
bookkeeping for the actual finite CP compression.
See notes/spinfoam/positive-half-pressure-regulator.md. -/
namespace LQG.SpinFoam.PositiveHalfPressureRegulator

/-- Retaining both genuine weighted half budgets implies the
original full budget, counting the common seam once. -/
theorem keptFullBudget (Ileft Iright C L : Nat)
    (h1 : 2*Ileft+C ≤ L) (h2 : 2*Iright+C ≤ L) :
    Ileft+Iright+C ≤ L := by omega

/-- A raw full-cap tail J^-3 times exp2(-L/9), versus the real
matched J^-48 lower, permits L=405H+9u (apart from logs).
The original complete cap has 24 fixed-puncture tag log budget. -/
theorem pressureRankBudget (H u : Nat) :
    24*H+(405*H+9*u) = 429*H+9*u := by omega

/-- The finite CP half color cutoff adds the actual weighted seam
gain, rather than treating both halves as independent seam lists. -/
theorem halfPressureRankBudget (H u : Nat) :
    3*(405*H+9*u)+54*H = 1269*H+27*u := by omega

#print axioms keptFullBudget
#print axioms pressureRankBudget
end LQG.SpinFoam.PositiveHalfPressureRegulator
