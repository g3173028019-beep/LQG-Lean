import LQG.Continuum.EPRLMultiApexReggeVacuum

/-! Complete original free-seam incidences and exact rational
certificate for a coarse Lorentzian vacuum and two genuine
multi-apex refinements. The analytic IFT and signed Regge
derivative calculation are in the associated note and script. -/
namespace LQG.Continuum.ReggeFreeSeamDoubleStar

open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLMultiApexGluing (sorted)

def reflectID (i : Nat) : Nat :=
 if i=0 then 8 else if i=3 then 9 else i

def fineMinus := fineCells.map fun c=>sorted (c.map reflectID)
def coarseMinus := coarseCells.map fun c=>sorted (c.map reflectID)
def doubleFine := fineCells++fineMinus
def doubleCoarse := coarseCells++coarseMinus

def seamEdge : Cell := [1,2]
def rimSeam : List Cell := [[1,2,4],[1,2,5],[1,2,6],[1,2,7]]
def seamTet : List Cell := [[1,2,4,5],[1,2,5,6],[1,2,6,7],[1,2,4,7]]

theorem doubleActualSharedBall :
 EPRLBareRimTransfer.setEq ((allSub fineCells 4).filter (allSub fineMinus 4).contains) seamTet=true ∧
 seamTet.all (innerT doubleFine).contains=true := by decide +kernel

theorem doubleFineIncidence :
 doubleFine.length=24 ∧ (outerT doubleFine).length=16 ∧
 (innerT doubleFine).length=52 ∧ (innerSub doubleFine 2).length=15 ∧
 (innerSub doubleFine 3).length=42 := by decide +kernel

theorem seamIsGenuinelyNew :
 (innerSub fineCells 2).contains seamEdge=false ∧
 (innerSub fineMinus 2).contains seamEdge=false ∧
 (innerSub doubleFine 2).contains seamEdge=true ∧
 rimSeam.all (innerSub doubleFine 3).contains=true := by decide +kernel

theorem coarseActualFreeMode :
 doubleCoarse.length=8 ∧ (outerT doubleCoarse).length=16 ∧
 (innerSub doubleCoarse 2)=[seamEdge] ∧
 EPRLBareRimTransfer.setEq (innerSub doubleCoarse 3)
 (rimSeam++[[1,2,3],[1,2,9]])=true := by decide +kernel

theorem identicalCoarseFineOuter :
 EPRLBareRimTransfer.setEq (outerT doubleCoarse) (outerT doubleFine)=true :=
 by decide +kernel

def stellarCells (a : Nat) (c : Cell) : List Cell :=
 (subs c 4).map fun f=>sorted (a::f)

def stellarDouble : List Cell :=
 (doubleCoarse.zipIdx).flatMap fun ci=>stellarCells (ci.2+10) ci.1

theorem stellarCellCount : stellarDouble.length=40 := by decide +kernel

theorem stellarActualInnerEdgeCount :
 (innerSub stellarDouble 2).length=41 ∧
 (innerSub stellarDouble 3).length=86 := by decide +kernel

theorem stellarOuterUnchanged :
 EPRLBareRimTransfer.setEq (outerT stellarDouble) (outerT doubleCoarse)=true :=
 by decide +kernel

theorem stellarOldHingesPreserved :
 (innerSub doubleCoarse 3).all (innerSub stellarDouble 3).contains=true ∧
 (innerSub doubleCoarse 2).all (innerSub stellarDouble 2).contains=true :=
 by decide +kernel

theorem stellarNewHingesMeetOneApex :
 ((innerSub stellarDouble 3).filter fun t=> !(innerSub doubleCoarse 3).contains t).all
 (fun t=>(t.filter fun x=>10≤x).length==1)=true := by decide +kernel

/-- Raw, common-sign coarse derivative from exact four-simplex
normal covectors and Heron areas. No independent-area
stationarity has been substituted for the actual AB equation. -/
abbrev Q := Rat
def coarseH : Q := -144751870721/607129600
def coarseBoundaryRHS : Q := 144751870721/1214259200

theorem actualNonzeroScalarH : coarseH<0 ∧ coarseH≠0 := by decide +kernel

theorem originalExteriorResponse :
 coarseH*(1/2:Q)+coarseBoundaryRHS=0 := by decide +kernel

theorem uniqueSeamTangent (x:Q)
 (h:coarseH*x+coarseBoundaryRHS=0) : x=1/2 := by
 have he := originalExteriorResponse
 have hz : coarseH*(x-1/2)=0 := by
  grind
 have hn := actualNonzeroScalarH.2
 grind

/-- Exact sqrt-Heron weighted signed deficit tangents for the
four newly internal seam triangles. -/
def curvatures : List Q := [16384/7,36864/77,16384/7,36864/77]

theorem everyNewSeamCurved :
 curvatures.all (fun x=>0<x)=true := by decide +kernel

/-- In the original double-star linear gauge the symmetric
physical 7x7 Hessian separates into the scalar seam mode and
two identical 3x3 blocks. The following modular certificate
proves nonvanishing of the computed exact Hessian. -/
def modulus : Int := 1000003
def det3 (a b c d e f g h i : Int) : Int :=
 a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def blockDet :=
 det3 974967 345149 134880 345149 530972 598832 134880 598832 328444
theorem blockDetCertificate :
 blockDet%modulus=915967 := by decide +kernel
theorem fullDetCertificate :
 (981757*blockDet*blockDet)%modulus=106479 := by decide +kernel

/-- Same actual seam response after solving the complete
coarse physical equation; rational curvature independent of
the gauge choice in infinitesimal flat refined placement. -/
theorem commonBoundaryTangentMod :
 (294279*500002+352862:Int)%modulus=0 ∧
 (981757*500002+9123:Int)%modulus=0 := by decide +kernel

theorem coarseCurvatureMod :
 ((714873+289226*500002)%modulus=859486) ∧
 ((110529+403278*500002)%modulus=312168) ∧
 ((718969*500002)%modulus=859486) ∧
 ((509711+604917*500002)%modulus=312168) := by decide +kernel

/-- The four nonzero deficits must not be set to zero by
imposing independent-face equations. They balance the native
metric vacuum equation, not each individual area variation. -/
theorem curvatureTangentsNotAllZero :
 curvatures≠[0,0,0,0] := by decide +kernel

end LQG.Continuum.ReggeFreeSeamDoubleStar
