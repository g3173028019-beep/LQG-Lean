import LQG.SpinFoam.GrowingPerronHalfBudget

/-! Exponent ledger for the physical macro-color covariance lower bound.
The continuous entropy and actual color readout derivation is in
notes/spinfoam/macro-color-covariance.md. -/
namespace LQG.SpinFoam.MacroColorCovariance

/-- Squared coefficients in the actual source-to-fixed-color norm
bound give a J^-26 individual macro color weight, and the covariance
determinant has the squared entropy exponent 52. -/
theorem colorEntropyExponents :
    2*(61-48 : Nat)=26 ∧ 2*26=52 ∧ 21+2*15=51 := by decide

/-- At most fifteen large covariance eigenvalues permit an exponent
no larger than 51+21 epsilon. Cleared rational exponent gap. -/
theorem determinantGap (p q d : Nat)
    (h : 21*p + 2*d < q) :
    51*q+21*p < 52*q-2*d := by omega

/-- With 36 genuine color variables, fewer than sixteen large
directions forces at least twenty-one small directions. -/
theorem smallDirections (r : Nat) (h : r < 16) :
    21 ≤ 36-r := by omega

#print axioms determinantGap
end LQG.SpinFoam.MacroColorCovariance
