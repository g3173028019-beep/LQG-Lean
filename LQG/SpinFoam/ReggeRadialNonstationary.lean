import Std.Tactic
/-! Exact summation by parts for the original independent radial
spin sum. The companion proves actual geometric nonresonance of
one middle radial derivative, for ALL local orientation patterns
on a true unequal-cap Lorentzian support patch. -/
namespace LQG.SpinFoam.ReggeRadialNonstationary
open Lean.Grind Std
variable {K:Type} [Field K]

def weighted (z:K) (f:Nat→K) : Nat→K
  | 0 => 0
  | n+1 => weighted z f n + z^n*f n

def backward (f:Nat→K) : Nat→K
  | 0 => f 0
  | n+1 => f (n+1)-f n

/-- Exact geometric-series discrete integration by parts with
the correct upper endpoint. Compactly supported actual spin
weights have zero boundary term. -/
theorem difference_identity (z:K) (f:Nat→K) (N:Nat):
    (1-z)*weighted z f (N+1) =
      weighted z (backward f) (N+1)-z^(N+1)*f N := by
  induction N with
  | zero =>
    simp [weighted,backward]
    grind only
  | succ n ih =>
    change (1-z)*(weighted z f (n+1)+z^(n+1)*f (n+1)) =
      weighted z (backward f) (n+1)+z^(n+1)*(f (n+1)-f n)
        -z^(n+2)*f (n+1)
    have hp:z^(n+2)=z^(n+1)*z:=by simp [Lean.Grind.Semiring.pow_succ]
    rw [hp]
    grind only

theorem compact_difference (z:K) (f:Nat→K) (N:Nat) (h:f N=0):
    (1-z)*weighted z f (N+1)=weighted z (backward f) (N+1) := by
  rw [difference_identity,h]
  grind

#print axioms difference_identity
#print axioms compact_difference
end LQG.SpinFoam.ReggeRadialNonstationary
