import LQG.Kinematics.WilsonGraphFrame
/-! Principal Gauss charge lost on deleting a genuine theta edge:
exact classical quadratic defect and the quantum squared-generator
identity. Vacuum in EVERY closed marginal is not equivalent to mere
gauge covariance of a reduced density. -/
namespace LQG.Kinematics.ThetaGaussDeletion
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def cost (x:V R):R:=x.dot x
def sub (x y:V R):V R:=x.plus y.neg
theorem exact_defect (a b:R)(x y w:V R):
 (a+b)*(a*cost (sub x w)+b*cost (y.plus w))=
 cost (sub (sub (V.scale a x) (V.scale b y)) (V.scale (a+b) w))+
 a*b*cost (x.plus y):=by
 dsimp [cost,sub,V.dot,V.scale,V.plus,V.neg];grind
theorem three_closed (x y z:V R)(fine:(x.plus y).plus z=V.zero)
 (keep_xy:x.plus y=V.zero)(keep_xz:x.plus z=V.zero):x=V.zero ∧ y=V.zero ∧ z=V.zero:=by
 have ax:=congrArg V.x fine;have ay:=congrArg V.y fine;have az:=congrArg V.z fine
 have bx:=congrArg V.x keep_xy;have byy:=congrArg V.y keep_xy;have bz:=congrArg V.z keep_xy
 have cx:=congrArg V.x keep_xz;have cy:=congrArg V.y keep_xz;have cz:=congrArg V.z keep_xz
 dsimp [V.plus,V.zero] at *
 constructor
 · apply V.ext <;>dsimp [V.zero]<;>grind
 constructor <;>apply V.ext <;>dsimp [V.zero]<;>grind
variable {I:Type}
def negative (f:I→R):I→R:=fun i=> -f i
/-- A is the remaining pair generator, B the dropped-edge generator
of the SAME color. They commute on the algebraic spin core because
they act on different edges; we do not impose Gauss again on Bψ. -/
theorem true_square (A B:(I→R)→I→R)(ψ:I→R)
 (a:∀f,A (negative f)=negative (A f))(b:∀f,B (negative f)=negative (B f))
 (separate:∀f,A (B f)=B (A f))(gauss:A ψ=negative (B ψ)):A (A ψ)=B (B ψ):=by
 calc
  A (A ψ)=negative (A (B ψ)):=by rw [gauss,a]
  _=negative (negative (B (B ψ))):=by rw [separate,gauss,b]
  _=_:=by funext i;dsimp [negative];grind
def occupied (n:Nat):Nat:=if n=0 then 0 else 1
theorem no_singleton (p q r:Nat)(a:p≤q+r)(b:q≤p+r)(c:r≤p+q)(pos:0<p+q+r):
 2≤occupied p+occupied q+occupied r:=by
 by_cases hp:p=0 <;>by_cases hq:q=0 <;>by_cases hr:r=0 <;>simp_all [occupied]<;>omega
/-- An exact balanced two-edge channel with opposite real fluxes is
the equality case when its third edge has zero spin. -/
theorem sharp_vector (x:V R):cost (x.plus x.neg)=0:=by
 dsimp [cost,V.dot,V.plus,V.neg];grind
#print axioms exact_defect
#print axioms three_closed
#print axioms true_square
#print axioms no_singleton
end LQG.Kinematics.ThetaGaussDeletion
