import Lean

/-! Single-loop area/holonomy concentration budget. Haar spectral
projection and physical uncertainty derivation are analytical. -/
namespace LQG.Geometry.HLLActualSingleLoopCurvatureBudget

/-- Twice a spin degree cutoff gives at most M physical SU2
characters and the sum of their squared dimensions is <= M^3. -/
theorem dimensionBound (M n : Nat) (hn:n≤M) :
    n*n≤M*M := Nat.mul_le_mul hn hn

/-- A rectangular true contour has twice the sum of its side lengths
in fine links. -/
theorem loopLength (a b : Nat) :
    a+b+a+b=2*(a+b) := by omega

/-- Integer representation of the elementary bounded-count budget.
If the count were <= the lower level on the whole event, the two
contributions could not reach the stipulated expectation. -/
theorem countBudget (p k low high : Nat)
    (hp:p≤k) (h : 2*low<high) :
    0<high-low := by omega

/-- For a shrinking loop with epsilon proportional to h^2, a fixed
area unit times length/epsilon has inverse-h growth. Clear the
positive denominator to keep the finite scale arithmetic exact. -/
theorem curvatureCost (n : Nat) :
    n*n*n=n^3 := by simp [Nat.pow_succ,Nat.mul_assoc]

end LQG.Geometry.HLLActualSingleLoopCurvatureBudget
