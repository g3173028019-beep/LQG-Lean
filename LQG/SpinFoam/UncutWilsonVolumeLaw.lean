import Lean

/- Actual multiplicity/volume and exponent ledger in the twice-half-Wilson
   EPRL band. No Lorentzian convergence statement is introduced as an axiom. -/
namespace LQG.SpinFoam.UncutWilsonVolumeLaw
open Lean.Grind

/-- Ordinary SU2 coupling with twice all spins. -/
def pairs (n m l : Nat) : Prop :=
    n≤m+l ∧ m≤n+l ∧ l≤n+m ∧ (n+m+l)%2=0
theorem twoHalfCuts {n m l : Nat} (a : pairs 1 1 l) (h : pairs n m l) :
    l=0 ∨ l=2 := by unfold pairs at *; omega
theorem sameLabelCut0 (n m : Nat) : pairs n m 0 ↔ n=m := by
  unfold pairs;omega
theorem allowedLongitudinal {n m l : Nat} (a : pairs 1 1 l) (h : pairs n m l) :
    n=m ∨ n=m+2 ∨ m=n+2 := by unfold pairs at *;omega
theorem equalPositiveHasBoth {n : Nat} (hn : n>0) :
    pairs 1 1 0 ∧ pairs 1 1 2 ∧ pairs n n 0 ∧ pairs n n 2 := by
  unfold pairs;omega
theorem ordinaryOneChannelAtSplit (n : Nat) :
    pairs n (n+2) 2 ∧ ¬pairs n (n+2) 0 := by unfold pairs;omega
theorem vacuumChannel : pairs 0 0 0 ∧ ¬pairs 0 0 2 := by unfold pairs; decide

variable {K : Type} [CommRing K]
theorem halfLoopGraspBond (j : K) :
    (4-1)*((2*j+1)^2-1) = 3*(4*j*(j+1)) := by grind only

/-- On a genuine two-channel block with off-diagonal grasp, Q² is a
    multiple of the identity. Statement after the conventional rephasing. -/
def symQ (a : K) (v : K × K) : K × K := (a*v.2, a*v.1)
theorem squareReadout (a : K) (v : K × K) :
    symQ a (symQ a v) = (a^2*v.1,a^2*v.2) := by
  apply Prod.ext <;> simp only [symQ] <;> grind only

theorem starGrowth (q : Int) :
    28-5*(24-q)-5*q = -92 := by omega
theorem momentBoundary (p : Int) :
    (p-92 < -2 ↔ p<90) ∧ 2*(46-1)=90 := by omega

#print axioms allowedLongitudinal
#print axioms squareReadout
end LQG.SpinFoam.UncutWilsonVolumeLaw
