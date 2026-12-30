import LQG.Kinematics.CyclicWilsonProjectedNorm
import LQG.Kinematics.WilsonTensorSpinCharacters
/-! The normalized spin-one character is NOT the fundamental Wilson
trace. Using its actual three-dimensional rotation trace, derive the
Haar mean squared character without assuming orthogonality. The twelve
oriented tetrahedral rotations (24 lifts counted modulo ± sign)
suffice for the fourth moment of the four quaternion coordinates.
Only normalize-after-integrating, not a discrete physical gauge group. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit
open Lean.Grind Tetra
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def tr4 (x:Spin R):R:=tr2 x*tr2 x
def vectorChar (x:Spin R):R:=TensorSpin.trace1 x.val
theorem is_triplet (x:Spin R):vectorChar x=tr2 x-1:=TensorSpin.spin_one _ x.property
def fourPower (x:R):R:=(x*x)*(x*x)
theorem quaternion_fourth (x:Spin R) (h:R) (half:2*h=1):
    sum12 (fun s p=>tr4 (hrot h half s p*x))=24:=by
  let a:=x.val.s;let b:=x.val.v.x;let c:=x.val.v.y;let d:=x.val.v.z
  let p (z:R):=fourPower z
  have mon:p (a+b+c+d)+p (a+b+c-d)+p (a+b-c+d)+p (a+b-c-d)+
      p (a-b+c+d)+p (a-b+c-d)+p (a-b-c+d)+p (a-b-c-d)=
      8*(p a+p b+p c+p d)+48*(a*a*b*b+a*a*c*c+a*a*d*d+b*b*c*c+b*b*d*d+c*c*d*d):=by
    dsimp only [p,fourPower];grind
  have norm:a*a+b*b+c*c+d*d=1:=by have v:=x.property;dsimp only [Q.norm,V.dot] at v;dsimp [a,b,c,d];grind
  have sq:(a*a+b*b+c*c+d*d)*(a*a+b*b+c*c+d*d)=1:=by rw [norm];grind
  have f (s:Sign) (g:Phase):tr4 (hrot h half s g*x)=
    p (2*((lift h s g).s*a-(lift h s g).v.dot x.val.v)):=by rfl
  simp only [sum12,sum3,sum4,f]
  dsimp [lift,signQ,cyclicQ,Q.eye,Q.prod,V.zero,V.ex,V.ey,V.ez,V.cross,V.dot,V.scale,V.plus]

  change _=24
  dsimp only [p,fourPower,a,b,c,d] at mon sq ⊢
  grind
theorem fourth (M:Mean R):M.I tr4=2:=by
  have half:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have p:Poly (tr4 (R:=R)):=poly_trace.mul poly_trace
  have eq:=M.invariant12 (2:R)⁻¹ half p
  simp only [quaternion_fourth,M.norm] at eq;grind
theorem unit_triplet (M:Mean R):M.I (fun x=>vectorChar x*vectorChar x)=1:=by
  have eq:(fun x:Spin R=>vectorChar x*vectorChar x)=(fun x=>tr4 x+(-2:R)*tr2 x+1):=by
    funext x;rw [is_triplet];unfold tr4;grind
  have p:Poly (tr4 (R:=R)):=poly_trace.mul poly_trace
  rw [eq,M.plus (p.add ((Poly.constant _).mul poly_trace)) (Poly.constant _),M.plus p ((Poly.constant _).mul poly_trace),
    M.norm,M.scale _ poly_trace,fourth,fundamental_square];grind
theorem channel_triplet (M:Mean R) (k m:Spin R):
    3*M.I (fun x=>vectorChar (x*k*x⁻¹*m))=vectorChar k*vectorChar m:=by
  have e:=shifted M k m 0 (-1)
  have w:(fun x:Spin R=>vectorChar (x*k*x⁻¹*m))=(fun x=>(0+probe k m x)*(0+probe k m x)+ -1):=by
    funext x;rw [is_triplet];change probe k m x*probe k m x-1=_;grind
  rw [w,e,is_triplet,is_triplet];unfold variance
  have v:=midpoint_pair k m
  have t:=Field.mul_inv_cancel (a:=(12:R)) (by grind);grind
#print axioms fourth
#print axioms unit_triplet
#print axioms channel_triplet
end LQG.Kinematics.PetalOrientation.MixedOrbit
