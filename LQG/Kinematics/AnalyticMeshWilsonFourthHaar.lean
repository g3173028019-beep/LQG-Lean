import LQG.Kinematics.AnalyticMeshFaceFixedBoundary
import LQG.Kinematics.AnalyticMeshShrinkingWilsonCurvature
/-! Exact fourth Haar moment of the physical fundamental SU(2) trace.
A finite subgroup quadrature is established *pointwise* for every unit
holonomy, and Haar translation then computes E[(Tr U)^4]=2. This fixes
the leading non-Gaussian cumulant of an actual many-face plate. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin V Q)
open LQG.Kinematics.PetalOrientation.WilsonReference.Fund
open LQG.Kinematics.PetalOrientation.MixedOrbit (poly_trace)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def fourth (x:R):R:=(x*x)*(x*x)
def sign (b:Bool)(x:R):R:=if b then x else -x
def half (i j k:Bool):Spin R:=⟨⟨2⁻¹,⟨sign i 2⁻¹,sign j 2⁻¹,sign k 2⁻¹⟩⟩,by
 have h:=Field.mul_inv_cancel (a:=(2:R)) (by grind)
 cases i <;> cases j <;> cases k <;> dsimp [sign,Q.norm,V.dot] <;> grind⟩
def rotations:List (Spin R):=
 [1,BoundaryPair.axis .i,BoundaryPair.axis .j,BoundaryPair.axis .k,
 half false false false,half false false true,half false true false,half false true true,
 half true false false,half true false true,half true true false,half true true true]
def total (f:Spin R→R):List (Spin R)→R | []=>0 | a::as=>f a+total f as
def f4 (q:Spin R):R:=fourth (tr q)
def bump (i j k:Bool)(a b c d:R):R:=a-sign i b-sign j c-sign k d
theorem trace_half (q:Spin R)(i j k:Bool):
 tr (half i j k*q)=bump i j k q.val.s q.val.v.x q.val.v.y q.val.v.z:=by
 have h:=Field.mul_inv_cancel (a:=(2:R)) (by grind)
 change 2*(2⁻¹*q.val.s-(sign i 2⁻¹*q.val.v.x+sign j 2⁻¹*q.val.v.y+sign k 2⁻¹*q.val.v.z))=_
 cases i <;> cases j <;> cases k <;> dsimp [bump,sign] <;> grind
theorem cubature (q:Spin R):total (fun p=>f4 (p*q)) rotations=24:=by
 dsimp only [rotations,total,f4]
 rw [ClosedCarrier.Laws.unitL]
 repeat rw [trace_half]
 have n:=congrArg (fun z:R=>24*z*z) q.property
 change fourth (2*q.val.s)+ (fourth (2*(0*q.val.s-(1*q.val.v.x+0*q.val.v.y+0*q.val.v.z)))+
  (fourth (2*(0*q.val.s-(0*q.val.v.x+1*q.val.v.y+0*q.val.v.z)))+
  (fourth (2*(0*q.val.s-(0*q.val.v.x+0*q.val.v.y+1*q.val.v.z)))+_)))=_
 dsimp [fourth,bump,sign,Q.norm,V.dot] at n ⊢
 grind
theorem sum_test {f:Spin R→R}(p:Test f)(ks:List (Spin R)):Test (fun x=>total (fun k=>f (k*x)) ks):=by
 induction ks with
 | nil=>exact .base (.constant _)
 | cons a as ih=>exact .sum (.translated a p) ih
theorem invariance (M:Haar R){f:Spin R→R}(p:Test f)(ks:List (Spin R)):
 M.I (fun x=>total (fun k=>f (k*x)) ks)=total (fun _=>M.I f) ks:=by
 induction ks with
 | nil=>exact M.norm 0
 | cons a as ih=>
   change M.I (fun x=>f (a*x)+total (fun k=>f (k*x)) as)=_
   rw [M.addTest (.translated a p) (sum_test p as),M.moveTest a p,ih];rfl
theorem actual_fourth (M:Haar R):M.I f4=2:=by
 have test:Test (f4 (R:=R)):=.base (poly_trace.mul poly_trace)
 have h:=invariance M test rotations
 rw [funext cubature,M.norm] at h
 dsimp only [rotations,total] at h
 grind
#print axioms cubature
#print axioms actual_fourth
end LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
