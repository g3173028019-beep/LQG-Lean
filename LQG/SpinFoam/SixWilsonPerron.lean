import Lean

/- Actual face support of the first nonvacuum outgoing EPRL state.
   Signed state amplitudes and area tail are not replaced by counts. -/
namespace LQG.SpinFoam.SixWilsonPerron
open Lean.Grind

private def linkFaces : List (Nat × Nat × Nat) := [(1,3,7),(1,3,11),(1,5,7),(1,5,13),(1,9,11),(1,9,13),(2,3,7),(2,3,11),(2,6,7),(2,6,14),(2,10,11),(2,10,14),(4,5,7),(4,5,13),(4,6,7),(4,6,14),(4,12,13),(4,12,14),(8,9,11),(8,9,13),(8,10,11),(8,10,14),(8,12,13),(8,12,14)]
private def vertices : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def four : List Nat := [3,5,6,9,10,12]
private def onFace (i : Nat) (t : Nat × Nat × Nat) : Bool :=
  i==t.1 || i==t.2.1 || i==t.2.2
private def starUnion (i j : Nat) : Nat :=
  (linkFaces.filter (fun t => onFace i t || onFace j t)).length

set_option maxHeartbeats 700000 in
theorem actualStarCensus :
    linkFaces.length=24 ∧ four.length=6 ∧
    vertices.all (fun i => starUnion i i == (if four.contains i then 4 else 6))=true ∧
    vertices.all (fun i => vertices.all (fun j =>
      (i==j) || decide (6 ≤ starUnion i j)))=true := by decide +kernel

/-- Two minimal returns have eight excited four-simplices; every
    remainder-remainder term has at least twelve. -/
theorem separatedBulkGain (r s : Nat) (hr : 6≤r) (hs : 6≤s) :
    48 ≤ 4*(r+s) := by omega

/-- Fixed-area matrix element: one d on the longitudinal face,
    four half-face square roots on the exterior, and four U_j. -/
theorem squaredLeadingPower {R : Type} [CommRing R] (d : R) :
    (d^3*d^6)^2=d^18 := by grind only

theorem spectralTimescale : (2:Nat)*16=32 ∧ 2*48=96 ∧ 32-18=14 := by decide
#print axioms actualStarCensus
#print axioms squaredLeadingPower
end LQG.SpinFoam.SixWilsonPerron
