import Std
namespace LQG.Canonical.QRLGMetric
open Lean.Grind Std
def quartic(k:Int):Int:=if k=0 then 6 else if k=1 ∨ k= -1 then -4 else if k=2 ∨ k= -2 then 1 else 0
def sine(k:Int):Int:=if k=1 then 1 else if k= -1 then -1 else 0
def stencil(dx dy:Int):Int×Int×Int:=(if dy=0 then quartic dx else 0,if dx=0 then quartic dy else 0,sine dx*sine dy)
theorem triangle:stencil 1 0=(-4,0,0) ∧ stencil (-1) 0=(-4,0,0) ∧ stencil 0 1=(0,-4,0) ∧ stencil 0 (-1)=(0,-4,0) ∧ stencil 1 1=(0,0,1) ∧ stencil (-1) (-1)=(0,0,1):=by decide +kernel
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem cycle(x y X Y u v w:R)(a:v*x^2=u*X^2)(b:w*y^2=v*Y^2)(e:w*x*y=u*X*Y):u*(X*Y)*(X*Y-x*y)=0:=by
 have h:=congrArg (fun t:R=>t*Y^2) a
 have k:=congrArg (fun t:R=>t*x^2) b
 have l:=congrArg (fun t:R=>t*(x*y)) e
 grind
theorem no_metric(x y u v w:R)(hx:0<x)(hy:0<y)(hw:0<u)
 (a:v*x^2=u*(x+1)^2)(b:w*y^2=v*(y+1)^2)(e:w*x*y=u*(x+1)*(y+1)):False:=by
 have h:=cycle x y (x+1) (y+1) u v w a b e
 have p:=OrderedRing.mul_pos (show 0<x+1 by grind) (show 0<y+1 by grind)
 have d:0<(x+1)*(y+1)-x*y:=by grind
 have k:=OrderedRing.mul_pos (OrderedRing.mul_pos hw p) d
 grind
theorem separate(x y z X Y:R): (X*y*z)^2*x^2=(x*y*z)^2*X^2 ∧ (X*Y*z)*(x*y)=(x*y*z)*(X*Y):=by constructor <;>grind
#print axioms triangle
#print axioms no_metric
#print axioms separate
end LQG.Canonical.QRLGMetric
