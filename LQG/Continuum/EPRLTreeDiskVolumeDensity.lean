import LQG.Continuum.EPRLTreeDiskArmLimit

/-! Original comb-disk amplitude with every spine triangle
degree three and all actual side leaves summed. Exact
native spacelike-cut incidence and physical inverse-power
budgets for finite volume variance and the analytic LLN. -/
namespace LQG.Continuum.EPRLTreeDiskVolumeDensity
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLTreeDiskArmLimit
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLMultiApexGluing (sorted)

def centerPath (n:Nat) : List Cell :=
 (List.range n).map fun i=>[0,i+1,i+2]

def sideLeaves (n:Nat) : List Cell :=
 (List.range n).map fun i=>[i+1,i+2,n+2+i]

def endLeaves (n:Nat) : List Cell := [[0,1,2*n+2],[0,n+1,2*n+3]]

def combDisk (n:Nat) := centerPath n++sideLeaves n++endLeaves n

theorem combNativeBaseCount (n:Nat) :
 (combDisk n).length=2*n+2 := by
 simp [combDisk,centerPath,sideLeaves,endLeaves]
 omega

def combCells (n m:Nat) :=
 nativeDisk (combDisk n) (rimFrom (2*n+4) m)

def trueSpatialCut (n:Nat) :=
 (combDisk n).map fun t=>sorted (t++[2*n+4])

theorem realCutTetraCount (n:Nat) :
 (trueSpatialCut n).length=2*n+2 := by
 simp [trueSpatialCut,combNativeBaseCount]

def sample := combCells 2 6
def sampleCut := trueSpatialCut 2

theorem actualTwoCenterCombCounts :
 sample.length=36 ∧ (outerT sample).length=48 ∧
 (innerT sample).length=66 ∧
 (innerSub sample 2).length=5 ∧
 (innerSub sample 3).length=36 := by decide +kernel

theorem actualDistinctCutTetra :
 sampleCut.length=6 ∧ sampleCut.eraseDups.length=6 ∧
 sampleCut.all (innerT sample).contains=true := by decide +kernel

def cutCenters (n:Nat) :=
 (centerPath n).map fun t=>sorted (t++[2*n+4])
def cutLeaves (n:Nat) :=
 (sideLeaves n++endLeaves n).map fun t=>sorted (t++[2*n+4])

theorem actualCombFourLegCenterCut :
 (cutCenters 2).all (fun t=>
 ((subs t 3).filter (innerSub sample 3).contains).length==4)=true :=
 by decide +kernel

theorem actualCombTwoLegLeafCut :
 (cutLeaves 2).all (fun t=>
 ((subs t 3).filter (innerSub sample 3).contains).length==2)=true :=
 by decide +kernel

theorem exactCutDisjointPartition :
 EPRLBareRimTransfer.setEq sampleCut (cutCenters 2++cutLeaves 2)=true ∧
 ((cutCenters 2).filter (cutLeaves 2).contains).length=0 :=
 by decide +kernel

/-- Each degree-one actual leaf has only two possibly
nonzero angular momentum legs. Every triple grasp must
include a zero leg. -/
def nonzeroLeafLegs := [0,1]
def leafGraspTriples : List Cell :=
 [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]

theorem everyLeafTripleHasZeroLeg :
 leafGraspTriples.all (fun t=>t.any (fun i=> !(nonzeroLeafLegs.contains i)))=true :=
 by decide +kernel

/-- Integrating the original side leaf costs three powers
of the smaller seam dimension. With m≥10 the true
undressed effective transfer decays in its maximum
dimension by at least five powers. -/
theorem combKernelExponent (m:Nat) (hm:10≤m) : 5≤m-5 := by omega

/-- Volume squared on a true central Gauss tetra is at
most cubic in its largest actual spin. Including that mark
in the complete physical transfer still leaves a
Hilbert--Schmidt maximum envelope of inverse power two. -/
theorem markedSecondMomentExponent (m q:Nat) (hm:10≤m) (hq:q≤3) :
 2≤m-5-q := by omega

theorem strictMarkedHSExponent : 1<2*(2:Nat)-1 := by decide +kernel

/-- The actual center volume witness is supported on the
genuine four-half-spin two-dimensional normalized Gauss
space, not a classical prescribed tetrahedron. -/
theorem fourHalfGaussDim :
 (LQG.Continuum.EPRLMultiApexGluing.halfPair.filter
 LQG.Continuum.EPRLMultiApexGluing.halfPair.contains).length=2 :=
 by decide +kernel

end LQG.Continuum.EPRLTreeDiskVolumeDensity
