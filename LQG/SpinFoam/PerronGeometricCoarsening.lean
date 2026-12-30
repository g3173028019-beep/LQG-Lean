import LQG.SpinFoam.PointwiseMirrorFullTransfer

/- Exact seam multiplicity and discrete spin-unit area arithmetic used
   in the dimensionally correct full Perron geometric coarse map. -/
namespace LQG.SpinFoam.PerronGeometricCoarsening
open LQG.SpinFoam.PointwiseMirrorFullTransfer
open Lean.Grind

def touches (x : Nat) (e : Nat × Nat) : Bool := e.1==x || e.2==x

theorem sixCycleCounts :
    seamE.length=6 ∧ seamV.length=6 ∧
    seamV.all (fun x => (seamE.filter (touches x)).length==2)=true := by decide +kernel

theorem doubledAreaAdjacent (n : Nat) :
    (n+1)*(n+3)=n*(n+2)+2*n+3 := by
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem doubledAreaSquare (n : Nat) :
    n*n≤3*n*(n+2) := by
  have h : n≤3*(n+2) := by omega
  calc
    n*n≤n*(3*(n+2)) := Nat.mul_le_mul_left n h
    _=3*n*(n+2) := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def geomSum {R : Type} [CommRing R] (x : R) : Nat → R
  | 0 => 0
  | n+1 => geomSum x n+x^n

theorem telescopingPower {R : Type} [CommRing R] (x : R) (n : Nat) :
    1-x^n=(1-x)*geomSum x n := by
  induction n with
  | zero => simp [geomSum,Semiring.pow_zero] <;> grind
  | succ n ih =>
    simp only [geomSum,Semiring.pow_succ]
    grind only

#print axioms sixCycleCounts
#print axioms doubledAreaSquare
#print axioms telescopingPower
end LQG.SpinFoam.PerronGeometricCoarsening
