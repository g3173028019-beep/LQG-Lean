import Init.Grind

namespace LQG.Continuum.EPRLPairedSpinEscape

/-! The unmeasured twelve-vertex EPRL ball. A nontrivial two-color
cut of its seven-vertex boundary singles out the large spin faces.
Finite incidences control the actual uncut sums in the companion note. -/
def ed : List (List Nat) :=
 [[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[2,3],[2,4],[2,5],[2,6],[2,7],
  [3,4],[3,5],[3,6],[3,7],[4,5],[4,7],[5,6],[6,7]]
def tr : List (List Nat) :=
 [[2,4,5],[1,4,5],[1,2,5],[1,2,4],[3,4,5],[2,3,5],[2,3,4],[1,3,5],
  [1,3,4],[2,5,6],[1,5,6],[1,2,6],[3,5,6],[2,3,6],[1,3,6],[2,6,7],
  [1,6,7],[1,2,7],[3,6,7],[2,3,7],[1,3,7],[2,4,7],[1,4,7],[3,4,7]]
def tetra : List (List Nat) :=
 [[1,2,4,5],[2,3,4,5],[1,3,4,5],[1,2,5,6],[2,3,5,6],[1,3,5,6],
  [1,2,6,7],[2,3,6,7],[1,3,6,7],[1,2,4,7],[2,3,4,7],[1,3,4,7]]
def mixed (s t : List Nat) : Bool := t.any s.contains && !(t.all s.contains)
def large (s t : List Nat) : Nat := (t.filter s.contains).length
def profile (s : List Nat) : Nat × Nat × Nat × Nat :=
 ((ed.filter (mixed s)).length,(tr.filter (mixed s)).length,
  (tetra.filter (fun t=>[1,3].contains (large s t))).length,
  (tetra.filter (fun t=>decide (large s t=2))).length)
def repr : List (List Nat) :=
 [[4],[4,5],[4,6],[4,5,6],[4,5,6,7],[1],[1,4],[1,4,5],[1,4,6],[1,4,5,6],[1,4,5,6,7]]
theorem cutOrbits : repr.map profile =
 [(5,9,6,0),(8,15,6,3),(10,18,12,0),(11,21,6,6),(12,24,0,12),
  (6,12,8,0),(9,17,6,4),(10,19,6,5),(12,22,4,8),(11,21,6,6),(10,20,8,4)] :=
 by decide +kernel

theorem exceptionalStarsIndependent :
 tetra.all (fun t=> !(t.contains 4 && t.contains 6))=true ∧
 profile [4]=profile [6] := by decide +kernel

theorem activeIncidences (s : List Nat) (h:s∈repr) :
 (profile s).1+4 ≤ (profile s).2.1 ∧
 3*(profile s).2.2.1+4*(profile s).2.2.2=2*(profile s).2.1 := by
 have cert : repr.all (fun t=>decide ((profile t).1+4≤(profile t).2.1 ∧
   3*(profile t).2.2.1+4*(profile t).2.2.2=2*(profile t).2.1))=true := by decide +kernel
 simpa using (List.all_eq_true.mp cert s h)

theorem localHyperbolicIntegrability :
 (5/3:Rat)<3 ∧ (5/4:Rat)<3 ∧ (2:Rat)<5/2 := by decide +kernel

theorem shellBudget (f e p : Nat) (gap:f+4≤e) (h:p≤f) : p+4≤e := by omega

end LQG.Continuum.EPRLPairedSpinEscape
