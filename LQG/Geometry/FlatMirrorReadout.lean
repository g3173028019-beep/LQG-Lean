import Std
namespace LQG.Geometry.FlatMirrorReadout
open Lean.Grind
variable {R:Type} [CommRing R]
def spinor (i u v:R):Nat→R×R
 | 0=>(u,v) | 1=>(v,i*u) | 2=>(u,-v) | _=>(v,-i*u)
def bracket (a b:R×R):R:=a.1*b.2-a.2*b.1
def bonds (i u v:R):R×R×R:=let z:=spinor i u v; (bracket (z 0) (z 1)*bracket (z 2) (z 3),bracket (z 0) (z 2)*bracket (z 1) (z 3),bracket (z 0) (z 3)*bracket (z 1) (z 2))
theorem actual (i u v:R) (ii:i*i= -1) (unit:u^2+v^2=1) : let t:=u^2-v^2;let c:=2*u^2*v^2;bonds i u v=(t+i*c,2*i*c,-t+i*c) := by
 have h:=congrArg (fun z:R=>(u^2-v^2)*z) unit
 have hj:=congrArg (fun z:R=>u^4*z) ii
 simp only [bonds,spinor,bracket];grind
theorem crossed (i u v:R) (ii:i*i= -1) (unit:u^2+v^2=1) : let t:=u^2-v^2;let c:=2*u^2*v^2; (bonds (-i) u v).1*(bonds i v u).1=c^2-t^2+2*i*t*c ∧ (bonds (-i) u v).2.1*(bonds i v u).2.1=4*c^2 := by
 have I: (-i)*(-i)= -1:=by grind
 have N:v^2+u^2=1:=by grind
 simp only [actual (-i) u v I unit,actual i v u ii N];grind
#print axioms actual
#print axioms crossed
end LQG.Geometry.FlatMirrorReadout
