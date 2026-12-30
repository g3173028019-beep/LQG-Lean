import LQG.Kinematics.AnalyticMeshGridTangentODE
import LQG.Kinematics.AnalyticMeshManifoldEndGerms
/-! Constant-colour electric flux at the two actual ends of a signed
adapted link. On the quaternion coefficient vector these are genuine
left and right pure-quaternion multiplications with the observed germ
signs. No su(2) commutator or matrix-action law is an axiom. -/
namespace LQG.Kinematics.KS
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
open LQG.Kinematics.AnalyticMesh (Side)
open LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Classic (Slot coord)
variable {R:Type}[CommRing R]
inductive Axis | x | y | z deriving DecidableEq, Repr
def next:Axis→Axis | .x=>.y | .y=>.z | .z=>.x
def unit:Axis→Q R | .x=>⟨0,⟨1,0,0⟩⟩ | .y=>⟨0,⟨0,1,0⟩⟩ | .z=>⟨0,⟨0,0,1⟩⟩
def sign:Side→R | .above=>1 | .below=> -1 | .on=>0
def perm:Axis→Slot→Slot
 | .x,.scalar=>.x | .x,.x=>.scalar | .x,.y=>.z | .x,.z=>.y
 | .y,.scalar=>.y | .y,.x=>.z | .y,.y=>.scalar | .y,.z=>.x
 | .z,.scalar=>.z | .z,.x=>.y | .z,.y=>.x | .z,.z=>.scalar
def weight (i:Axis)(a b:R):Slot→R
 | .scalar=> -(a+b)
 | .x=>match i with | .x=>a+b | .y=>a-b | .z=>b-a
 | .y=>match i with | .x=>b-a | .y=>a+b | .z=>a-b
 | .z=>match i with | .x=>a-b | .y=>b-a | .z=>a+b
structure Mono (R:Type) where
 ix:Slot→Slot
 coeff:Slot→R
def op (i:Axis)(a b:R):Mono R:=⟨perm i,weight i a b⟩
def use (k:Mono R)(f:Slot→R)(i:Slot):R:=k.coeff i*f (k.ix i)
def cyc (i:Axis)(a b:R):Mono R:=op (next (next i)) (2*a*a) (-2*b*b)
theorem actual (i:Axis)(a b:R)(p:Q R)(s:Slot):
 use (op i a b) (coord p) s=a*coord ((unit i).prod p) s+b*coord (p.prod (unit i)) s:=by
 cases i <;> cases s <;> dsimp [use,op,unit,perm,weight,coord,Q.prod,V.dot,V.plus,V.cross,V.scale] <;> grind
theorem bracket (i:Axis)(a b:R)(f:Slot→R)(s:Slot):
 use (op i a b) (use (op (next i) a b) f) s-use (op (next i) a b) (use (op i a b) f) s=use (cyc i a b) f s:=by
 cases i <;> cases s <;> dsimp [use,op,cyc,perm,weight,next] <;> grind
theorem double (i:Axis)(a b:R)(f:Slot→R)(s:Slot):
 use (op (next i) a b) (use (cyc i a b) f) s-use (cyc i a b) (use (op (next i) a b) f) s=
 use (op i (4*(a*a*a)) (4*(b*b*b))) f s:=by
 cases i <;> cases s <;> dsimp [use,op,cyc,perm,weight,next] <;> grind
theorem actual_sign (s:Side):(sign (R:=R) s)*sign s*sign s=sign s:=by cases s <;> dsimp [sign] <;> grind
abbrev Ports:=Side×Side
def edge (i:Axis)(p:Ports):Mono R:=op i (sign p.1) (-sign p.2)
def edge2 (i:Axis)(p:Ports):Mono R:=cyc i (sign p.1) (-sign p.2)
def times (a:R)(g:Mono R):Mono R:=⟨g.ix,fun k=>a*g.coeff k⟩
theorem signed_double (i:Axis)(p:Ports)(f:Slot→R)(s:Slot):
 use (edge (next i) p) (use (edge2 i p) f) s-use (edge2 i p) (use (edge (next i) p) f) s=
 use (times 4 (edge i p)) f s:=by
 rw [show use (edge (next i) p) (use (edge2 i p) f) s-use (edge2 i p) (use (edge (next i) p) f) s=_
          from double i (sign p.1) (-sign p.2) f s]
 have a:=actual_sign (R:=R) p.1;have b:=actual_sign (R:=R) p.2
 cases i <;> cases s <;> dsimp [edge,op,use,times,weight,perm] <;> grind
#print axioms actual
#print axioms signed_double
end LQG.Kinematics.KS
