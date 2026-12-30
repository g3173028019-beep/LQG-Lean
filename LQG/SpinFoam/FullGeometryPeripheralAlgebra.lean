import Lean

/- Exact peripheral multi-geometry corner multiplicity arithmetic.
   The actual full EPRL fixed-algebra identification and support domains
   are substantive analytic arguments in the companion note. -/
namespace LQG.SpinFoam.FullGeometryPeripheralAlgebra
open Lean.Grind

def rowCorners (a : Nat) : List Nat → Nat
  | [] => 0
  | b::bs => a*b+rowCorners a bs
def cornerTotal : List Nat → List Nat → Nat
  | [], _ => 0
  | a::as, bs => rowCorners a bs+cornerTotal as bs

theorem rowCorners_eq (a : Nat) (bs : List Nat) :
    rowCorners a bs=a*bs.sum := by
  induction bs with
  | nil => simp [rowCorners]
  | cons b bs ih => simp [rowCorners,ih,Nat.mul_add]

theorem cornerTotal_eq (as bs : List Nat) :
    cornerTotal as bs=as.sum*bs.sum := by
  induction as with
  | nil => simp [cornerTotal]
  | cons a as ih => simp [cornerTotal,rowCorners_eq,ih,Nat.add_mul]

theorem blockRankSquare (r : List Nat) :
    cornerTotal r r=r.sum^2 := by
  rw [cornerTotal_eq]
  simp [Nat.pow_succ]

theorem periodTwoSplit {R : Type} [CommRing R] (a b c d : R) :
    (a+b)*(c+d)=(a*c+b*d)+(a*d+b*c) := by grind only

#print axioms blockRankSquare
#print axioms periodTwoSplit
end LQG.SpinFoam.FullGeometryPeripheralAlgebra
