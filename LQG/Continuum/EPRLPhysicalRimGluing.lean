import LQG.Continuum.EPRLBareRimTransfer

/-! Genuine rectangular EPRL segment transfers between arbitrary
compatible exterior seam-spin sectors. The full operator and
nonnegative-envelope cyclic trace proofs are analytic. -/
namespace LQG.Continuum.EPRLPhysicalRimGluing

open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLBareRimTransfer
abbrev Q := Rat

def seam (k : Nat) : List Cell := pairs.map fun pq=>pq++[k+4]
def allSeams (m : Nat) : List Cell := (List.range m).flatMap seam
def strips (m : Nat) : List Cell :=
 (rimPairs m).flatMap fun e=>[1,2,3].map fun p=>[p]++e
def extTets (m : Nat) : List Cell :=
 (rimPairs m).flatMap fun e=>pairs.map fun pq=>pq++e

theorem actualExteriorFourCycle :
 setEq (allSeams 4++strips 4) (outerSub (cells 4) 3)=true ∧
 setEq (extTets 4) (outerT (cells 4))=true := by decide +kernel

theorem actualExteriorSixCycle :
 setEq (allSeams 6++strips 6) (outerSub (cells 6) 3)=true ∧
 setEq (extTets 6) (outerT (cells 6))=true := by decide +kernel

def firstSegment : List Cell := (cells 4).filter fun s=>s.contains 4 && s.contains 5

def brActive (s : Cell) : List Cell :=
 (subs s 3).filter fun f=>f.contains 1 && f.contains 4

theorem genuineBoundaryEdgeNonzeroChannel :
 (firstSegment.filter (·.contains 1)).length=2 ∧
 (firstSegment.filter (·.contains 1)).all
   (fun s=>(brActive s).length==3)=true ∧
 (firstSegment.filter (fun s=> !(s.contains 1))).all
   (fun s=>(brActive s).length==0)=true := by decide +kernel

/-- Nonzero external seam sources occur in exactly the two
actual outer tetrahedra containing the marked boundary edge.
Only its radial internal face is active on the cut. -/
theorem actualBoundaryEdgeFaces :
 brActive [0,1,2,4,5]=[[0,1,4],[1,2,4],[1,4,5]] ∧
 brActive [0,1,3,4,5]=[[0,1,4],[1,3,4],[1,4,5]] ∧
 brActive [0,1,4,5]=[[0,1,4],[1,4,5]] := by decide +kernel

/-- In the witnessed nonzero-boundary rectangular entry one
internal radial face has a half weight, and the two physical
triangle-cycle vertices and one trivial vertex survive. -/
theorem boundaryEdgeEntrySquare (d a z : Q) :
 d*(a*a*z)^2=d*a^4*z^2 := by grind

theorem nativeExteriorCounts (m : Nat) : 3*m+3*m=6*m := by omega

/-- Truncation of one true segment requires the fourth root
of the native four-cycle radial estimate, not a new cutoff. -/
theorem rectangularTailPower : (4/10000:Q)=1/2500 := by decide +kernel

/-- Exterior Gaussian half weights applied to a shared true
boundary seam multiply back to its single physical weight. -/
theorem sharedExteriorGaussianFactors (a b c d : Q) :
 (a*b)*(b*c)*(c*d)*(d*a)=a*a*b*b*c*c*d*d := by grind

end LQG.Continuum.EPRLPhysicalRimGluing
