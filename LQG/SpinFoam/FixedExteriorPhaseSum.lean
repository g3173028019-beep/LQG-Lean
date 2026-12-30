import Lean

/- The algebra of the exact unit-parity spin summation by parts and
   the incidence-dependent polynomial budget of the original 24-cell.
   No claim of Lean verification of the analytic CP1 integration. -/
namespace LQG.SpinFoam.FixedExteriorPhaseSum
open Lean.Grind

def weighted {R : Type} [CommRing R] (z : R) : List R → R
  | [] => 0
  | a :: xs => a + z * weighted z xs

def differences {R : Type} [CommRing R] (prev : R) : List R → List R
  | [] => [-prev]
  | a :: xs => (a-prev) :: differences a xs

theorem weighted_diff {R : Type} [CommRing R] (z prev : R) (xs : List R) :
    weighted z (differences prev xs) = (1-z)*weighted z xs-prev := by
  induction xs generalizing prev with
  | nil => simp only [weighted, differences]; grind only
  | cons a xs ih =>
    simp only [weighted, differences, ih]
    grind only

def iterated {R : Type} [CommRing R] : Nat → List R → List R
  | 0,xs => xs
  | k+1,xs => iterated k (differences 0 xs)

theorem weighted_iterated {R : Type} [CommRing R] (z : R) (k : Nat) (xs : List R) :
    weighted z (iterated k xs) = (1-z)^k * weighted z xs := by
  induction k generalizing xs with
  | zero => simp only [iterated, Semiring.pow_zero]; grind only
  | succ k ih =>
    simp only [iterated, ih, weighted_diff, Semiring.pow_succ]
    grind only

theorem parity_step {R : Type} [CommRing R] (z : R) (e : Nat) (xs : List R) :
    z^e * weighted (z*z) (differences 0 xs) =
       (1-z*z)*(z^e * weighted (z*z) xs) := by
  rw [weighted_diff]
  grind only

def degrees : List Nat := [6,6,4,6,4,4,6,6,4,4,6,4,6,6]
theorem actualIncidenceBudget :
    degrees.length=14 ∧ degrees.sum=72 ∧
    degrees.count 4=6 ∧ degrees.count 6=8 := by decide

theorem actualPolynomialBudget :
    (14 : Nat)+72+14=100 ∧ 100+6=106 ∧ 2*36=72 ∧ 6+6+1=13 := by decide

theorem radialTailBudget : (3 : Int) - 24/2 = -9 ∧ (14-1 : Nat)+36=49 := by decide

#print axioms weighted_diff
#print axioms weighted_iterated
#print axioms actualIncidenceBudget
end LQG.SpinFoam.FixedExteriorPhaseSum
