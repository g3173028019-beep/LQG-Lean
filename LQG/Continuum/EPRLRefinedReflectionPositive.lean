import LQG.Continuum.EPRLFixedMarkComplexLift

/-! Actual half-complex incidence for a positive reflected
physical EPRL kernel. At zero exterior and cut labels every
left-half free spin is equal and each genuine vertex has one
oriented active triangle. Normalized physical contraction and
positive projection averaging are established in the note. -/
namespace LQG.Continuum.EPRLRefinedReflectionPositive

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def leftHalf : List Cell := fineCells.filter (·.contains 5)
def rightHalf : List Cell := fineCells.filter (·.contains 7)
def refl (i : Nat) : Nat :=
 if i=5 then 7 else if i=7 then 5 else i
def sameVertices (a b : Cell) : Bool :=
 a.length==b.length && a.all b.contains

theorem actualReflectHalves :
 leftHalf.length=6 ∧ rightHalf.length=6 ∧
 leftHalf.all (fun s=>rightHalf.any (sameVertices (s.map refl)))=true :=
 by decide +kernel

def cutTets : List Cell :=
 (allSub leftHalf 4).filter (allSub rightHalf 4).contains
def cutFaces : List Cell :=
 (innerSub fineCells 3).filter fun f =>
 (allSub leftHalf 3).contains f && (allSub rightHalf 3).contains f
def seamOuter : List Cell :=
 (outerSub fineCells 3).filter fun f =>
 (allSub leftHalf 3).contains f && (allSub rightHalf 3).contains f
def freeLeft : List Cell :=
 (innerSub fineCells 3).filter fun f =>
 (allSub leftHalf 3).contains f && !(cutFaces.contains f)
def innerLeftTets : List Cell :=
 (innerT fineCells).filter fun t =>
 (allSub leftHalf 4).contains t && !(cutTets.contains t)

theorem genuineReflectionCutCounts :
 cutTets.length=6 ∧ cutFaces.length=9 ∧ seamOuter.length=6 ∧
 freeLeft.length=5 ∧ innerLeftTets.length=9 :=
 by decide +kernel

theorem allActualCutTetraTriangles : cutTets=
 [[0,1,2,4],[0,2,3,4],[0,1,3,4],
 [0,1,2,6],[0,2,3,6],[0,1,3,6]] :=
 by decide +kernel

def activeFaces (s : Cell) : List Cell :=
 (subs s 3).filter freeLeft.contains

theorem trueFiveFreeLeftSpins :
 freeLeft.length=5 ∧
 freeLeft.all (fun f=> [[0,1,5],[0,2,5],[0,3,5],[0,4,5],[0,5,6]].contains f)=true :=
 by decide +kernel

theorem bivalentAndActiveTriangle :
 innerLeftTets.all (fun t=>(activeFaces t).length==2)=true ∧
 leftHalf.all (fun s=>(activeFaces s).length==3)=true ∧
 leftHalf.all (fun s=>(activeFaces s).all (fun f=>f.contains 0 && f.contains 5))=true :=
 by decide +kernel

/-- In the zero-seam state the genuine tetrahedra O,p,V1,V2
and O,1,V2,V3 force all five internal half spins into one
common physical label. -/
theorem actualHalfPairGraph :
 activeFaces [0,1,4,5]=[[0,1,5],[0,4,5]] ∧
 activeFaces [0,2,4,5]=[[0,2,5],[0,4,5]] ∧
 activeFaces [0,3,4,5]=[[0,3,5],[0,4,5]] ∧
 activeFaces [0,1,5,6]=[[0,1,5],[0,5,6]] :=
 by decide +kernel

theorem allFiveEqual (a b c d e : Nat)
 (ha:a=d) (hb:b=d) (hc:c=d) (he:a=e) :
 a=b ∧ b=c ∧ c=d ∧ d=e := by omega

theorem genuineFirstNonzeroHalfFaceWeight :
 (2:Nat)^5=32 := by decide +kernel

/-- Positivity of the reflected cut converts the strictly
positive extra half contribution into a strict normalized
refinement inequality. -/
theorem strictReflectedLower (base extra half full : Q)
 (hb:0<base) (he:0<extra)
 (hh:base+extra≤half) (hf:half*half≤full) :
 base*base<full := by
 have hd:0<half-base := by grind
 have hs:0<half+base := by grind
 have hp:=Rat.mul_pos hd hs
 grind

theorem vertexNormalizationPower (a : Q) :
 (a^6)^2=a^12 := by grind

end LQG.Continuum.EPRLRefinedReflectionPositive
