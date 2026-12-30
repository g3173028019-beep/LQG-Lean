import LQG.SpinFoam.PointwiseMirrorFullTransfer

/-! Weighted true half-cap budget for positive principal EPRL states.
The Hilbert-Schmidt positive block and growing-h tail proof is in
notes/spinfoam/growing-perron-half-budget.md. -/
namespace LQG.SpinFoam.GrowingPerronHalfBudget
open LQG.SpinFoam.PointwiseMirrorFullTransfer
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def halfInteriorEdges := rEdges.filter (fun e => !seamE.contains e)
def seamTriangles := rFaces.filter (fun t => seamE.any (fun e => containsEdge e t))

/- The actual six boundary triangles each contain one seam edge
and two interior edges; the two shared interior edges have multiplicity two.
There are no new independent seam variables. -/
set_option maxHeartbeats 1200000 in
theorem actualSeamIncidence :
    halfInteriorEdges.length = 15 ∧ seamTriangles.length = 6 ∧
    seamTriangles.all (fun t =>
      (seamE.filter (fun e => containsEdge e t)).length == 1 &&
      (halfInteriorEdges.filter (fun e => containsEdge e t)).length == 2) = true ∧
    (halfInteriorEdges.filter (fun e => edgeInc seamTriangles e == 2)) =
      [(1,3),(12,13)] ∧
    halfInteriorEdges.all (fun e => decide (edgeInc seamTriangles e ≤ 2)) = true :=
  by decide +kernel

/-- Cleared sum of the six actual compact polygon log comparisons.
The named ten logs are precisely their incident interior edges,
and z is the aggregate of the other five nonnegative internal logs. -/
theorem seamBudget
    (H a b c d e f g h i j z c1 c2 c3 c4 c5 c6 : Nat)
    (h1 : c1 ≤ H+a+b) (h2 : c2 ≤ H+a+c)
    (h3 : c3 ≤ H+d+e) (h4 : c4 ≤ H+f+g)
    (h5 : c5 ≤ H+h+i) (h6 : c6 ≤ H+j+g) :
    c1+c2+c3+c4+c5+c6 ≤ 2*(a+b+c+d+e+f+g+h+i+j+z)+6*H := by
  omega

/-- Both high weighted half budgets force a high true full budget,
where the common seam log is counted only once in the full graph. -/
theorem bothHigh (L C Ileft Iright : Nat)
    (h1 : L < 2*Ileft+C) (h2 : L < 2*Iright+C) :
    L < Ileft+Iright+C := by omega

/-- The real half rank counts each internal and common seam color once.
The weighted budget does not count the seam twice. -/
theorem halfRankExponent (I C L H : Nat)
    (h1 : C ≤ 2*I+6*H) (h2 : 2*I+C ≤ L) :
    4*(I+C+12*H) ≤ 3*L+54*H := by omega

/-- The actual pressure lower J^-48 and absolute full tail J^-3
give the weighted mean threshold 405; the half rank exponent
is (3/4)*405+27/2 = 1269/4. -/
theorem normalizedThreshold :
    9*(48-3 : Nat) = 405 ∧ 3*405+54 = 1269 := by decide

#print axioms actualSeamIncidence
#print axioms seamBudget
#print axioms bothHigh
#print axioms halfRankExponent
end LQG.SpinFoam.GrowingPerronHalfBudget
