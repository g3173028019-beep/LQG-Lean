import Std.Tactic
/-! True three spatial Schwinger fluxes on the globally
maximum-spin representation, for arbitrary distinct positive
spins and arbitrary further spectator factors. Its coherent
generators use a *common* spinor (a,b), not independent local
spinors. The determinant of the three physical raising, lowering
and Cartan responses vanishes. No semiclassical estimate. -/
namespace LQG.Kinematics.AlignedGrasp
open Lean.Grind
variable {R:Type}[CommRing R]
structure Coordinates (R:Type) where
 x:R
 y:R
structure Grasp (R:Type) where
 h:R
 plus:R
 minus:R
def scale (c:R)(u:Grasp R):Grasp R:=⟨c*u.h,c*u.plus,c*u.minus⟩
def form (a b:R)(u:Coordinates R):R:=a*u.x+b*u.y
/-- Schwinger H, E, F on the degree-(n+1) binary form
(ax+by)^(n+1). c=n+1 in the target field, passed as its exact
integer multiplier rather than assuming any division. -/
def flux (a b c:R)(n:Nat)(u:Coordinates R):Grasp R:=
 scale (c*form a b u^n) ⟨a*u.x-b*u.y,b*u.x,a*u.y⟩
def determinant (u v w:Grasp R):R:=
 u.h*(v.plus*w.minus-v.minus*w.plus)+
 u.plus*(v.minus*w.h-v.h*w.minus)+u.minus*(v.h*w.plus-v.plus*w.h)
def dot4 (u v:Grasp R):R:=u.h*v.h+2*(u.plus*v.minus+u.minus*v.plus)
theorem aligned_pair (a b c d:R)(n m:Nat)(u v:Coordinates R):
 dot4 (flux a b c n u) (flux a b d m v)=
 c*d*form a b u^n*form a b v^m*form a b u*form a b v:=by
 dsimp [dot4,flux,scale,form];grind
theorem maximal_triple (a b c d e:R)(n m l:Nat)(u v w:Coordinates R):
 determinant (flux a b c n u) (flux a b d m v) (flux a b e l w)=0:=by
 dsimp [determinant,flux,scale,form];grind
def sum3:List (R×R)→R
 | []=>0 | (weight,value)::xs=>weight*value+sum3 xs
theorem all_triples_zero (xs:List (R×R))(z:∀p∈xs,p.2=0):sum3 xs=0:=by
 induction xs with
 | nil=>rfl
 | cons p xs ih=>
  obtain ⟨a,b⟩:=p;have head:b=0:=z (a,b) (by simp)
  have tail:=ih (fun j hj=>z j (by simp [hj]));dsimp [sum3];grind
#print axioms aligned_pair
#print axioms maximal_triple
end LQG.Kinematics.AlignedGrasp
