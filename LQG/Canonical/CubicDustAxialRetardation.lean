import Std

namespace LQG.Canonical.CubicDustAxialRetardation

open Lean.Grind

def posNum : Nat := 17695876370859044241408
def posDen : Nat := 127060920000000000000000
def negNum : Nat := 1505378371826550638592
def negDen : Nat := 1493614080000000000000000

/-- The fourth root of the ratio of the two original top-band
coefficients is exactly 24/7 (not a ratio fitted to wave fronts). -/
theorem branchRatio :
    posNum*negDen*7^4 = negNum*posDen*24^4 := by decide

/-- Coefficients are indexed downwards from each known maximum
degree. The convolution at deficit r is the usual coefficient of
a product in these reversed variables. -/
def conv (a b : Nat → Rat) (r : Nat) : Rat :=
  ((List.range (r+1)).map (fun j => a j * b (r-j))).sum

def traceCoeff (T U : Nat → Rat) : Nat → (Nat → Rat)
  | 0 => fun r => if r=0 then 2 else 0
  | 1 => T
  | n+2 => fun r =>
    conv T (traceCoeff T U (n+1)) r -
      (if 2 ≤ r then conv U (traceCoeff T U n) (r-2) else 0)

/-- U has degree six instead of eight; its contribution cannot
reach the extreme displacement of the next doubled time derivative. -/
theorem degreeGap (n : Nat) : 6+4*n < 4*(n+2) := by omega

theorem topStep (T U : Nat → Rat) (n : Nat) :
    traceCoeff T U (n+2) 0 = T 0 * traceCoeff T U (n+1) 0 := by
  simp [traceCoeff, conv, List.range_succ] <;> grind

/-- Exact noncancellation at every nonzero farthest order, for
the general power-sum recurrence P_(n+2)=T P_(n+1)-U P_n. -/
theorem allExtreme (T U : Nat → Rat) (n : Nat) :
    traceCoeff T U (n+1) 0 = (T 0)^(n+1) := by
  induction n with
  | zero => simp [traceCoeff]
  | succ n ih =>
    rw [topStep T U n, ih, Semiring.pow_succ]
    grind

end LQG.Canonical.CubicDustAxialRetardation
