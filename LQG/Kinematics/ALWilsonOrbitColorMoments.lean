import LQG.Kinematics.WilsonPetalOrientation
/-! Exact first, second, and oriented third magnetic tensors of a
common frame, via the 24 proper signed Cartesian rotations. For
these tensor degrees the finite group has precisely the SO(3)
invariants. Importantly the same rotation is used on all loops. -/
namespace LQG.Kinematics.OrbitMagnetic
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
variable {R:Type}[CommRing R]
inductive Axis | x | y | z deriving DecidableEq,Repr
def component (v:V R):Axis→R | .x=>v.x | .y=>v.y | .z=>v.z
inductive Half | id | x | y | z deriving DecidableEq
def sign:Half→Axis→R
 | .id,_=>1 | .x,.x=>1 | .y,.y=>1 | .z,.z=>1 | _,_=> -1
def sumFour (f:Half→R):R:=f .id+f .x+f .y+f .z
inductive Perm | xyz | yzx | zxy | xzy | zyx | yxz deriving DecidableEq
def index:Perm→Axis→Axis
 | .xyz,i=>i
 | .yzx,.x=>.y | .yzx,.y=>.z | .yzx,.z=>.x
 | .zxy,.x=>.z | .zxy,.y=>.x | .zxy,.z=>.y
 | .xzy,.x=>.x | .xzy,.y=>.z | .xzy,.z=>.y
 | .zyx,.x=>.z | .zyx,.y=>.y | .zyx,.z=>.x
 | .yxz,.x=>.y | .yxz,.y=>.x | .yxz,.z=>.z
def parity:Perm→R | .xyz|.yzx|.zxy=>1 | _=>-1
def orient (p:Perm):Axis→R | .z=>parity p | _=>1
def entry (p:Perm)(v:V R)(i:Axis):R:=orient p i*component v (index p i)
def rotate (s:Half)(p:Perm)(v:V R)(i:Axis):R:=sign s i*entry p v i
def sumSix (f:Perm→R):R:=f .xyz+f .yzx+f .zxy+f .xzy+f .zyx+f .yxz
def eps:Axis→Axis→Axis→R
 | .x,.y,.z|.z,.x,.y|.y,.z,.x=>1 | .x,.z,.y|.y,.x,.z|.z,.y,.x=>-1 | _,_,_=>0
theorem each_proper (s:Half)(p:Perm)(u v w:V R):
 V.vol (⟨rotate s p u .x,rotate s p u .y,rotate s p u .z⟩:V R)
  (⟨rotate s p v .x,rotate s p v .y,rotate s p v .z⟩:V R)
  (⟨rotate s p w .x,rotate s p w .y,rotate s p w .z⟩:V R)=V.vol u v w:=by
 cases p <;> cases s <;> dsimp [rotate,sign,entry,orient,parity,index,component,V.vol,V.dot,V.cross] <;> grind
theorem four_one (p:Perm)(a:V R)(i:Axis):sumFour (fun s=>rotate s p a i)=0:=by
 cases i <;> dsimp [sumFour,rotate,sign] <;> grind
theorem four_two (p:Perm)(a b:V R)(i j:Axis):
 sumFour (fun s=>rotate s p a i*rotate s p b j)=if i=j then 4*entry p a i*entry p b j else 0:=by
 cases i <;> cases j <;> simp [sumFour,rotate,sign] <;> grind
theorem four_three (p:Perm)(a b c:V R)(i j k:Axis):
 sumFour (fun s=>rotate s p a i*rotate s p b j*rotate s p c k)=
 if i≠j ∧ j≠k ∧ i≠k then 4*entry p a i*entry p b j*entry p c k else 0:=by
 cases i <;> cases j <;> cases k <;> simp [sumFour,rotate,sign] <;> grind
theorem first (a:V R)(i:Axis):sumSix (fun p=>sumFour (fun s=>rotate s p a i))=0:=by
 simp only [four_one];dsimp [sumSix];grind
theorem second (a b:V R)(i j:Axis):
 sumSix (fun p=>sumFour (fun s=>rotate s p a i*rotate s p b j))=
 if i=j then 8*a.dot b else 0:=by
 simp only [four_two]
 cases i <;> cases j <;> simp [sumSix,entry,orient,parity,index,component,V.dot] <;> grind
theorem third (a b c:V R)(i j k:Axis):
 sumSix (fun p=>sumFour (fun s=>rotate s p a i*rotate s p b j*rotate s p c k))=
 4*eps i j k*V.vol a b c:=by
 simp only [four_three]
 cases i <;> cases j <;> cases k <;> simp [sumSix,eps,entry,orient,parity,index,component,V.vol,V.dot,V.cross] <;> grind
#print axioms each_proper
#print axioms second
#print axioms third
end LQG.Kinematics.OrbitMagnetic
