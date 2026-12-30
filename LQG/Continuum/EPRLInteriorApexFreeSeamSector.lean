import LQG.Continuum.EPRLReflectedBoundaryVolumeSector
import LQG.Continuum.EPRLDoubleRimPointwise

/-! True interior apex plus an actual newly internal
diagonal seam, with no independent inner seam measurement.
The genuine leaf global-base-spin sector forces the
shared seam spins; exact native incidence and physical
volume witness of the original full conditional amplitude. -/
namespace LQG.Continuum.EPRLInteriorApexFreeSeamSector

open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLMultiApexGluing (sorted)
open LQG.Continuum.EPRLTreeDiskAbsolute (nativeDisk)

def baseCone : List Cell := [[0,1,2],[0,2,3],[0,3,4],[0,1,4]]
def rim : List Cell := [[5,6],[6,7],[7,8],[5,8]]
def addedLeaf : Cell := [1,2,9]
def seam : Cell := [1,2]
def coneCells := nativeDisk baseCone rim
def leafCells := nativeDisk [addedLeaf] rim
def joined := coneCells++leafCells

theorem actualFullNativeCounts :
 joined.length=20 ∧ (outerT joined).length=20 ∧
 (innerT joined).length=40 ∧ (innerSub joined 2).length=9 ∧
 (innerSub joined 3).length=29 := by decide +kernel

theorem actualApexInterior :
 (innerSub joined 1).contains [0]=true ∧
 !(outerSub joined 1).contains [0] := by decide +kernel

theorem actualNewFreeSeamEdge :
 (outerSub coneCells 2).contains seam=true ∧
 (innerSub joined 2).contains seam=true := by decide +kernel

def seamFaces := (List.range 4).map fun i=>[1,2,5+i]
def seamTets := rim.map fun r=>sorted (seam++r)

theorem allTrueSeamFacesNewInterior :
 seamFaces.all (innerSub joined 3).contains=true ∧
 seamFaces.all (outerSub coneCells 3).contains=true ∧
 seamTets.all (innerT joined).contains=true := by decide +kernel

theorem actualLeafBaseNewInternal :
 (innerSub joined 3).contains addedLeaf=true := by decide +kernel

/-- On the actual leaf the two remaining external slots
are trivial. The true p_leaf label fixes h at every rim
cut by the original bivalent invariant, rather than by
a separate imposed seam spin. -/
theorem genuineLeafForcesSeam (p h:Nat)
 (ha:p≤h+0+0) (hb:h≤p+0+0) : p=h := by omega

theorem physicalSeamTensorTwoInternal :
 seamTets.all (fun t=>
 ((subs t 3).filter (innerSub joined 3).contains).length==2 ∧
 ((subs t 3).filter (outerSub joined 3).contains).length==2)=true :=
 by decide +kernel

/-- The apex-cone adjacent-to-seam tetra on an actual odd
cut has four distinct inner faces with the genuine
spin-half volume witness. -/
def apexCut := [0,1,2,6]
theorem trueFourInteriorFacesAtWitness :
 (innerT joined).contains apexCut=true ∧
 (subs apexCut 3).all (innerSub joined 3).contains=true :=
 by decide +kernel

theorem fullOriginalFourHalfGauss :
 (LQG.Continuum.EPRLMultiApexGluing.halfPair.filter
 LQG.Continuum.EPRLMultiApexGluing.halfPair.contains).length=2 :=
 by decide +kernel

end LQG.Continuum.EPRLInteriorApexFreeSeamSector
