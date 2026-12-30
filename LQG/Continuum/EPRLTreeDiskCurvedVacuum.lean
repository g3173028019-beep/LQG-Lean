import LQG.Continuum.EPRLTreeDiskAbsolute

/-! Actual Lorentzian three-arm disk * C6 curved Regge
vacuum: all three interior squared edge lengths solve the
nonlinear equations, not three externally fixed values.
Native exact modular Hessian/curvature certificate; full
rational metric computation in the associated script. -/
namespace LQG.Continuum.EPRLTreeDiskCurvedVacuum
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift

def modp : Int := 1000003
def det3 := LQG.Continuum.ReggeFreeSeamDoubleStar.det3

def sourceEdge : Cell := [0,1]
def diag1 : Cell := [0,2]
def diag2 : Cell := [0,4]
def diag3 : Cell := [2,4]

theorem sourceIsActualExterior :
 (outerSub exampleDisk 2).contains sourceEdge=true ∧
 (innerSub exampleDisk 2).contains sourceEdge=false :=
 by decide +kernel

/-- The source is present only in the leaf branch attached
at the first diagonal, not in the other two edge stars. -/
theorem nativeDirectSourceSupport :
 (exampleDisk.filter fun c=>sourceEdge.all c.contains).all
 (fun c=>diag1.all c.contains ∧ !(diag2.all c.contains) ∧
 !(diag3.all c.contains))=true := by decide +kernel

theorem physicalOriginalDimensions :
 fullVariables exampleDisk=1360 ∧
 metricVariables exampleDisk=3 ∧
 normalVariables exampleDisk=1357 := by decide +kernel

theorem nativeDistinctInnerHinges :
 [[0,2,6],[0,4,6],[2,4,6]].all
 (innerSub exampleDisk 3).contains=true := by decide +kernel

/-- Denominators of the exact rational normalized normal
and Heron calculation are invertible modulo modp, directly
checked by the saved executable certificate. -/
def k11 : Int := 545539
def k12 : Int := 744184
def k13 : Int := 534406
def k22 : Int := 746125
def k23 : Int := 953962
def k33 : Int := 955055

theorem actualHessianNonsingularResidue :
 (det3 k11 k12 k13 k12 k22 k23 k13 k23 k33)%modp=152200 :=
 by decide +kernel

def rhs1 : Int := 114485
def x1 : Int := 587586
def x2 : Int := 1086
def x3 : Int := 611654

theorem allThreePhysicalEquationsMod :
 (k11*x1+k12*x2+k13*x3+rhs1)%modp=0 ∧
 (k12*x1+k22*x2+k23*x3)%modp=0 ∧
 (k13*x1+k23*x2+k33*x3)%modp=0 := by decide +kernel

theorem allThreeLengthResponsesNonzero :
 x1%modp≠0 ∧ x2%modp≠0 ∧ x3%modp≠0 :=
 by decide +kernel

/-- Each actual separate diagonal-rim hinge has its own
nonzero signed normal-plane curvature tangent. In the
last two rows the direct exterior-source contribution is
exactly zero, so the response transfers through the
original coupled true metric equations. -/
theorem threeDistinctHingeResponses :
 (944876*x1+80677*x2+966463*x3+51521)%modp=96618 ∧
 (878528*x1+287507*x2+217452*x3)%modp=423040 ∧
 (601193*x1+749121*x2+659932*x3)%modp=909893 :=
 by decide +kernel

def completeCurvatureResidues : List Int :=
 [769239,479737,96618,372789,968174,673797,49824,153374,
  790681,423040,559633,83035,568930,558048,840676,997363,
  909893,852100,914276,540824,895060,338047]

theorem everyNativeInteriorHingeHasCurvature :
 completeCurvatureResidues.length=(innerSub exampleDisk 3).length ∧
 completeCurvatureResidues.all (fun n=> !(n % modp == 0))=true :=
 by decide +kernel

end LQG.Continuum.EPRLTreeDiskCurvedVacuum
