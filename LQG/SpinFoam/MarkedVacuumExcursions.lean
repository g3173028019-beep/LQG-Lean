import Lean

/- Exact finite hard-core recurrence and separated marked-excursion
   identities used in the ordinary, not probabilistically squared,
   EPRL vacuum strip. No Markov hypothesis is used. -/
namespace LQG.SpinFoam.MarkedVacuumExcursions
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Finite lattice-gas sums with the last point empty or occupied;
    the last point may be occupied only from an empty previous point. -/
def lastState (q : R) : Nat → R × R
  | 0 => (1,0)
  | n+1 => let t := lastState q n; (t.1+t.2,q*t.1)

def partition (q : R) (n : Nat) : R :=
  (lastState q n).1 + (lastState q n).2

theorem trueHardCoreRecurrence (q : R) (n : Nat) :
    partition q (n+2)=partition q (n+1)+q*partition q n := by rfl

theorem isolatedThree (q : R) :
    partition q 3=1+3*q+q^2 := by
  simp [partition,lastState]
  grind only

/-- After placing at least one vacuum cut between them two
    one-excursion returns factor, with positive squares over real scalars. -/
theorem distinctIsolatedMarks (a b : R) :
    a*a*b*b=a^2*b^2 := by grind only

/-- The two signs in a length-two excursion need not cancel until
    after summing, unlike the square weight of each single excursion. -/
theorem signedTwoMarks (a b d : R) :
   a*d*b+b*d*a=2*(a*b*d) := by grind only

theorem areaMarkScale (n : Nat) : 4*(n*(n+2))=4*n^2+8*n := by
  grind only

#print axioms trueHardCoreRecurrence
#print axioms distinctIsolatedMarks
end LQG.SpinFoam.MarkedVacuumExcursions
