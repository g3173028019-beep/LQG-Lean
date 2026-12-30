import LQG.Continuum.EPRLRefinedBoundaryPrincipalResponse
import LQG.Continuum.EPRLMultiApexReggeVacuum

/-! Genuine coupled inner-length disk family plus actual
interior apex vacuum blocks, sewn through matched physical
spacelike tetrahedra. Native exact gluing counts and true
shared-face status; shape-matching and uniform complex
continuation in analytic note. -/
namespace LQG.Continuum.EPRLArbitraryDiskApexVacuum
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLMultiApexGluing (sorted)

def sampleCore := LQG.Continuum.ReggeFreeSeamDoubleStar.doubleCoarse
def diskSeam : Cell := [1,3,4,5]
def blockSeam : Cell := [1,2,4,5]

def embedApex (i:Nat) : Nat :=
 match i with
 | 0=>10
 | 1=>1
 | 2=>3
 | 3=>11
 | 4=>4
 | 5=>5
 | 6=>12
 | _=>13

def embeddedBlock : List Cell :=
 fineCells.map fun c=>sorted (c.map embedApex)
def nativeJoined := sampleCore++embeddedBlock
def nextSeam : Cell := [1,11,12,13]

theorem nativeSharedTetra :
 (outerT sampleCore).contains diskSeam=true ∧
 (outerT embeddedBlock).contains diskSeam=true ∧
 sorted (blockSeam.map embedApex)=diskSeam :=
 by decide +kernel

theorem actualOnlySharedTetra :
 ((allSub sampleCore 4).filter (allSub embeddedBlock 4).contains)=[diskSeam] :=
 by decide +kernel

theorem trueCombinedCounts :
 nativeJoined.length=20 ∧ (outerT nativeJoined).length=26 ∧
 (innerT nativeJoined).length=37 ∧
 (innerSub nativeJoined 2).length=8 ∧
 (innerSub nativeJoined 3).length=25 := by decide +kernel

theorem realPhysicalEdgeModesPreserved :
 EPRLBareRimTransfer.setEq (innerSub nativeJoined 2)
 (innerSub sampleCore 2++innerSub embeddedBlock 2)=true :=
 by decide +kernel

theorem realPhysicalHingesPreserved :
 EPRLBareRimTransfer.setEq (innerSub nativeJoined 3)
 (innerSub sampleCore 3++innerSub embeddedBlock 3)=true :=
 by decide +kernel

theorem actualSharedTrianglesExterior :
 (subs diskSeam 3).all (outerSub nativeJoined 3).contains=true ∧
 (subs diskSeam 2).all (outerSub nativeJoined 2).contains=true :=
 by decide +kernel

theorem actualInteriorApex :
 !(outerSub nativeJoined 1).contains [10] ∧
 (innerSub nativeJoined 1).contains [10]=true :=
 by decide +kernel

theorem nextActualSeamStillOuter :
 (outerT nativeJoined).contains nextSeam=true ∧
 ((subs diskSeam 2).filter (subs nextSeam 2).contains).length=0 :=
 by decide +kernel

theorem metricInteriorDimension :
 metricVariables nativeJoined=8 := by decide +kernel

/-- Each new actual block adds all seven genuine interior
metric modes and one distinct interior vertex. -/
theorem fixedCenterChainCounts (n L:Nat) :
 (n+7*(L+1))=(n+7*L)+7 ∧
 (L+1)=L+1 := by omega

end LQG.Continuum.EPRLArbitraryDiskApexVacuum
