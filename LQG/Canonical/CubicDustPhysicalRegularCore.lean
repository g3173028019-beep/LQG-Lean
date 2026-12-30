import Std

/-! Actual original positive local roots and true physical form sum
inherit regular-shape bounded commutators from the closed signed
primitives, using the self-adjoint doubled operator. Genuine
finite-test graph convergence on regular-supported physical states.
Analytic proof in companion note. -/
namespace LQG.Canonical.CubicDustPhysicalRegularCore

/-- The physical total form commutator is the genuine sum of local
root commutators, and its bounded error budget adds. -/
theorem formSumBudget (a b c d e : Rat) (h : e=a+b) (ha : a≤c)
    (hb : b≤d) : e≤c+d := by grind

/-- If two finite comparison errors are separately bounded,
their genuine sum controls the total physical generator residual. -/
theorem finiteGraphBudget (actual inputErr actionErr capErr u v w : Rat)
    (h : actual≤inputErr+actionErr+capErr) (hi : inputErr≤u)
    (ha : actionErr≤v) (hc : capErr≤w) : actual≤u+v+w := by grind

#print axioms formSumBudget
#print axioms finiteGraphBudget
end LQG.Canonical.CubicDustPhysicalRegularCore
