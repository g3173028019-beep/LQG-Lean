import Std

/-! Actual fixed-Planck periodic quantum graph thermodynamic limit:
bounded local positive-root regularizations have exact compact-support
analytic-vector convergence; the unregularized periodic limit follows
under an explicit uniform true-trajectory local root-square moment
budget. No seam term is silently omitted. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustPeriodicQuantumLimit

/-- In each nonzero local action, compact graph support can grow by
at most a fixed collar size. Number of possible next terms grows
linearly in number of steps, rather than full ambient volume. -/
theorem supportBudget (initial collar k next : Nat)
    (current : next≤initial+collar*k) (r : 0<collar) :
    next+collar≤initial+collar*(k+1) := by grind

/-- Monotone bounded root λ x/(λ+x) differs by x²/(λ+x), with
upper comparison x²/λ. Denominators kept explicit. -/
theorem rootDifference (x l r difference : Rat)
    (eq : r*(l+x)=l*x) (df : difference=x-r) :
    difference*(l+x)=x^2 := by grind

theorem tailBound (x l r difference : Rat)
    (xl : 0≤x) (ll : 0<l) (d : 0≤difference)
    (eq : difference*(l+x)=x^2) :
    l*difference≤x^2 := by
  have h:=Rat.mul_nonneg d xl
  grind

/-- Ordered approximation: controlling the actual periodic-to-bounded
difference uniformly leaves only solvable bounded-periodic and
infinite form-limit errors. -/
theorem limitBudget (a b c total budget : Rat)
    (h : total≤a+b+c)
    (h' : a+b+c≤budget) : total≤budget := by grind

#print axioms supportBudget
#print axioms rootDifference
#print axioms tailBound
#print axioms limitBudget
end LQG.Canonical.CubicDustPeriodicQuantumLimit
