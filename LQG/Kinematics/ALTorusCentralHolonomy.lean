import LQG.Kinematics.WilsonGraphFrame
/-! Genuine SU₂ torus handle relation and central curvature:
an ordinary commuting pair has parallel imaginary parts,
whereas a pair with commutator −I consists exactly of two
orthogonal unit imaginary quaternions. No trace-only root
selection is assumed. -/
namespace LQG.Kinematics.TorusFlat
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def word (u v:Spin R):Q R:=((u.val.prod v.val).prod u.val.bar).prod v.val.bar
def size (u v:Spin R):R:=(u.val.v.cross v.val.v).dot (u.val.v.cross v.val.v)
theorem trace_defect (u v:Spin R):(word u v).tr=2-4*size u v:=by
 have a:=u.property;have b:=v.property
 have mul:=congrArg (fun e:R=>e*v.val.norm) a
 dsimp [word,size,Q.tr,Q.prod,Q.bar,Q.norm,V.dot,V.cross,V.plus,V.scale,V.neg] at *
 grind
def linear (u v:Spin R):V R:=(V.scale u.val.s v.val.v).plus (V.scale v.val.s u.val.v)
theorem scalar_from_anti (u v:Spin R)
 (scalar:u.val.s*v.val.s=u.val.v.dot v.val.v)(vec:linear u v=V.zero):
 u.val.s=0 ∧ v.val.s=0 ∧ u.val.v.dot v.val.v=0:=by
 have a:=u.property;have b:=v.property
 have x:=congrArg (fun z:V R=>z.dot u.val.v) vec
 have y:=congrArg (fun z:V R=>z.dot v.val.v) vec
 dsimp [linear,Q.norm,V.plus,V.scale,V.zero,V.dot] at *
 grind
theorem anti_iff (u v:Spin R):
 (u.val.prod v.val).s= -(v.val.prod u.val).s ∧
 (u.val.prod v.val).v=(v.val.prod u.val).v.neg ↔
 u.val.s=0 ∧ v.val.s=0 ∧ u.val.v.dot v.val.v=0:=by
 constructor
 · rintro ⟨a,b⟩
   apply scalar_from_anti
   · dsimp [Q.prod,V.dot] at *;grind
   · have x:=congrArg V.x b;have y:=congrArg V.y b;have z:=congrArg V.z b
     dsimp [Q.prod,V.cross,V.scale,V.plus,V.neg] at x y z
     apply V.ext <;>dsimp [linear,V.zero,V.plus,V.scale] <;>grind
 · rintro ⟨a,b,h⟩
   dsimp [V.dot] at h
   constructor
   · dsimp [Q.prod,V.dot];grind
   · apply V.ext <;>dsimp [Q.prod,V.cross,V.scale,V.plus,V.neg] <;>grind
theorem commute_iff (u v:Spin R):
 u.val.prod v.val=v.val.prod u.val ↔ u.val.v.cross v.val.v=V.zero:=by
 constructor
 · intro h
   have x:=congrArg (fun z:Q R=>z.v.x) h
   have y:=congrArg (fun z:Q R=>z.v.y) h
   have z:=congrArg (fun z:Q R=>z.v.z) h
   apply V.ext <;>dsimp [Q.prod,V.cross,V.scale,V.plus,V.zero] at * <;>grind
 · intro h
   have x:=congrArg V.x h;have y:=congrArg V.y h;have z:=congrArg V.z h
   apply Q.ext <;>dsimp [Q.prod,V.dot,V.cross,V.scale,V.plus,V.zero] at * <;>grind
#print axioms trace_defect
#print axioms anti_iff
#print axioms commute_iff
end LQG.Kinematics.TorusFlat
