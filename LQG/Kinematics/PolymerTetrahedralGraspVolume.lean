import LQG.Kinematics.PolymerFourSpinFlux
/-! The tetrahedron volume used by the inverse-volume weighting comes
from the genuine three-face grasp. Its absolute value is constant and
strictly nonzero throughout the complete four-j=1/2 Gauss sector. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four
open Lean.Grind Matter
variable {C:Type} [CommRing C]
inductive Axis | x | y | z
def pauli (s:Scalars C):Axis→(Bool→C)→Bool→C
 | .x=>sx | .y=>sy s | .z=>sz
def product3 (s:Scalars C)(i j k:Axis)(f:Ket C)(a b c d:Bool):C:=
 pauli s i (fun x=>pauli s j (fun y=>pauli s k (fun z=>f x y z d) c) b) a
def grasp (s:Scalars C)(f:Ket C)(a b c d:Bool):C:=
 product3 s .x .y .z f a b c d-product3 s .x .z .y f a b c d+
 (product3 s .y .z .x f a b c d-product3 s .y .x .z f a b c d)+
 (product3 s .z .x .y f a b c d-product3 s .z .y .x f a b c d)
def comm (f:Ket C)(a b c d:Bool):C:=w12 (w13 f) a b c d-w13 (w12 f) a b c d
/-- [W₁₂,W₁₃]=4iQ, Q=J₁·(J₂×J₃). This holds on all magnetic vectors. -/
theorem signed_grasp (s:Scalars C)(f:Ket C)(a b c d:Bool):
 2*comm f a b c d=s.i*grasp s f a b c d:=by
 have hi:=s.isq
 cases a <;> cases b <;> cases c <;> dsimp [comm,w12,w13,grasp,product3,pauli,sx,sy,sz,signB] <;> grind
theorem comm_ket (u v:C):comm (ket u v)=ket (u+2*v) (-2*u-v):=by
 funext a b c d;cases a <;> cases b <;> cases c <;> cases d <;>
 dsimp [comm,w12,w13,ket,A,B,epsB] <;> grind
theorem grasp_ket (s:Scalars C)(u v:C):grasp s (ket u v)=ket (-2*s.i*(u+2*v)) (-2*s.i*(-2*u-v)):=by
 funext a b c d
 have h:=signed_grasp s (ket u v) a b c d;rw [comm_ket] at h
 have hi:=s.isq
 dsimp [ket] at h ⊢;grind
/-- (8Q)^2 = 12 I, equivalently Q²=3 I/16. -/
theorem grasp_square (s:Scalars C)(f:Ket C)(h:Gauss f)(a b c d:Bool):
 grasp s (grasp s f) a b c d=12*f a b c d:=by
 rw [recover s f h,grasp_ket,grasp_ket]
 have hi:=s.isq;dsimp [ket];grind
#print axioms signed_grasp
#print axioms grasp_square
end LQG.Kinematics.Polymer.Bond.Dressed.Four
