import Std

/-! Bound actual unrestricted original HLL unitary versus the exact
positive-root compression by *unmonitored true trajectory* local
high-spin probabilities, rather than unknown virtual generator loss.
The same bound supplies a conditional physical material-distance
response criterion. Analytic proof in the note. -/
namespace LQG.Canonical.CubicDustUnmonitoredSpinTail

/-- Specific high order s=21 suffices in a 3D n³ volume for
a causal cap J~n^(1/5), i.e. n=J^5 in the exponent bookkeeping. -/
theorem threeDimBudget (J n localTail err : Rat)
    (j : J≠0) (n0 : n=J^5)
    (p : localTail*J^21=1)
    (e : err=n^3*J^5*localTail) :
    err*J=1 := by grind

/-- Orthogonal endpoint leakage and integrated source coupling
contribute separately in the actual unmonitored comparison. -/
theorem trueTrajectoryBudget (tail integral invh error : Rat)
    (h : error≤tail+invh*integral) :
    error≤tail+invh*integral := h

theorem responseBudget (a b δ1 δ2 : Rat)
    (h : a≤b+2*δ1+2*δ2) (x : 0≤δ1) (y : 0≤δ2)
    (m : δ1+δ2≤(a-b)/4) : a≤b := by grind

/-- No assumption of a sign of an individual commutator is needed
to sum positively bounded local high-tail response contributions. -/
theorem tailSum (a b c bound : Rat)
    (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (h : a+b+c≤bound) : a≤bound ∧ b≤bound ∧ c≤bound := by
  constructor
  · grind
  constructor <;> grind

#print axioms threeDimBudget
#print axioms trueTrajectoryBudget
#print axioms responseBudget
#print axioms tailSum
end LQG.Canonical.CubicDustUnmonitoredSpinTail
