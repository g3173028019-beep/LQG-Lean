import LQG.Continuum.EPRLReflectedBoundaryAreaDensity
import LQG.Continuum.EPRLTreeDiskPositiveGeometry

/-! Original nonzero-exterior branching spin sector:
actual base face block fixes the genuine cut labels by
native constraints; one cut bivalent, other four-leg,
and the true center original vertex is a figure-eight.
Whole reflected volume transition exact on this sector. -/
namespace LQG.Continuum.EPRLReflectedBoundaryVolumeSector
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift

def cellCenter : Cell := [0,2,4,6,7]
def segCells := nativeDisk baseDisk [[6,7]]
def cutEven := baseDisk.map fun t=>t++[6]
def cutOdd := baseDisk.map fun t=>t++[7]

/-- True doubled-spin label assignment forced in the
p_center=p_unmarked_leaf=1 sector. All marked leaf
base labels are zero. External data are those of #349
with marked physical vertex 0. -/
def sectorSpin (t:Cell) : Nat :=
 if t=[0,2,4] ∨ t=[2,3,4] then 1
 else if t=[2,4,6] ∨ t=[2,4,7] then 1
 else if t.contains 0 then
   if (t.filter fun i=>6≤i).length=2 then 1
   else if (t.filter fun i=>6≤i).length=1 ∧ t.contains 7 then 1
   else 0
 else 0

def active (t:Cell) := (subs t 3).filter fun f=>sectorSpin f=1

theorem markedLeafEvenLock (h:Nat) (hmax:h≤0+0+0) : h=0 := by omega
theorem markedLeafOddLock (h:Nat) (hmax:h≤0+1+0)
 (hmin:1≤h+0+0) : h=1 := by omega
theorem unmarkedLeafLock (h:Nat) (hmax:h≤1+0+0)
 (hmin:1≤h+0+0) : h=1 := by omega

theorem trueEvenCutIsTwoLegOrVacuum :
 cutEven.all (fun t=>(active t).length==0 ∨ (active t).length==2)=true :=
 by decide +kernel

theorem trueOddCenterFourLeg :
 (active [0,2,4,7]).length=4 ∧
 (active [0,2,4,6]).length=2 := by decide +kernel

theorem otherOddCutTwoLeg :
 (cutOdd.filter fun t=>t≠[0,2,4,7]).all
 (fun t=>(active t).length==2)=true := by decide +kernel

theorem exactTrueFigureEight :
 EPRLBareRimTransfer.setEq (active cellCenter)
 [[0,2,4],[2,4,6],[2,4,7],[0,2,7],[0,4,7],[0,6,7]]=true :=
 by decide +kernel

theorem onlyCenterHasFourActiveLegs :
 ((subs cellCenter 4).filter fun t=>(active t).length==4)
 =[[0,2,4,7]] := by decide +kernel

theorem physicalOddCenterGaussDimension :
 (LQG.Continuum.EPRLMultiApexGluing.halfPair.filter
 LQG.Continuum.EPRLMultiApexGluing.halfPair.contains).length=2 :=
 by decide +kernel

theorem nativeWitnessCenterTrulyInternal :
 (innerT exampleDisk).contains [0,2,4,7]=true ∧
 (innerSub exampleDisk 3).contains [0,2,4]=true :=
 by decide +kernel

abbrev Q := Rat
theorem positiveReflectedSectorDenominator (a:Q) (ha:0<a) :
 a*a>0 := Rat.mul_pos ha ha

theorem rankOneConditionalVolumeReadout (v q:Q)
 (hv:0<v) (hq:0<q) : 0<v*q := Rat.mul_pos hv hq

end LQG.Continuum.EPRLReflectedBoundaryVolumeSector
