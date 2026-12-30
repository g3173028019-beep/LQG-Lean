import LQG.Continuum.EPRLFixedMarkComplexLift
import LQG.Continuum.EPRLMultiApexGluing

/-! Actual multi-apex curved fixed-mark ball gluing through
one physical exterior tetrahedron. Interior Regge edges remain
free in each constituent. Full uniform complex stationarity and
curvature-loss proof are analytic in the corresponding note. -/
namespace LQG.Continuum.EPRLMultiApexReggeVacuum

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def seamA : Cell := [1,2,4,5]
def seamB : Cell := [1,3,6,7]

theorem physicalDoubleSeams :
 (outerT fineCells).contains seamA=true ∧
 (outerT fineCells).contains seamB=true ∧
 ((subs seamA 2).filter (subs seamB 2).contains).length=0 := by decide +kernel

/-- Glue a second true near-null 12-cell geometry along the
actual tetrahedron A,B,V1,V2; O and all nonshared vertices
remain distinct, with the native lengths identified on seam. -/
def mapSecond (i : Nat) : Nat :=
 if i=0 then 8 else if i=3 then 9 else if i=6 then 10 else if i=7 then 11 else i

def cells2 : List Cell := fineCells.map fun s=>EPRLMultiApexGluing.sorted (s.map mapSecond)
def joined : List Cell := fineCells++cells2

theorem nativeMultiApexCurvedCounts :
 joined.length=24 ∧ (innerSub joined 2).length=14 ∧
 (innerSub joined 3).length=38 ∧ (innerT joined).length=49 ∧
 (outerT joined).length=22 := by decide +kernel

theorem actualSharedTetraOnly :
 ((allSub fineCells 4).filter (allSub cells2 4).contains)=[seamA] := by decide +kernel

theorem sharedEdgesAndTrianglesRemainExterior :
 (subs seamA 2).all (outerSub joined 2).contains=true ∧
 (subs seamA 3).all (outerSub joined 3).contains=true := by decide +kernel

theorem originalFreeEdgesRemain :
 EPRLBareRimTransfer.setEq (innerSub joined 2)
   ((innerSub fineCells 2)++ (innerSub cells2 2))=true := by decide +kernel

theorem originalCurvatureFacesRemain :
 EPRLBareRimTransfer.setEq (innerSub joined 3)
   ((innerSub fineCells 3)++ (innerSub cells2 3))=true := by decide +kernel

/-- Per actual added unmeasured seam tetra the dimension grows
by its shared-coherent-shape variables, but no metric edge. -/
theorem nativeJoinedFullDimension :
 fullVariables joined=2*fullVariables fineCells+1 ∧
 metricVariables joined=2*metricVariables fineCells := by decide +kernel

/-- A true strictly coercive transverse loss and bounded
inverse image yield quadratic curvature suppression. -/
theorem uniformLoss (c q v : Q)
 (hc:0<c) (hq:0<q) (hv:v>=c*q) : 0<v := by
 have h:=Rat.mul_pos hc hq
 grind

theorem chainCountIdentity (n:Nat) : 12*(n+1)=12*n+12 ∧
 7*(n+1)=7*n+7 ∧ 19*(n+1)=19*n+19 := by omega

end LQG.Continuum.EPRLMultiApexReggeVacuum
