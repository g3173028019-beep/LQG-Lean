import LQG.Geometry.SimplexMetricSpectrum
namespace LQG.Geometry.SimplexFlatVertex
open LQG.Geometry.SimplexMetricSpectrum
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
def scale (n:Int) (z:Z):Z:=(n*z.1,n*z.2)
def cmul (x y:Z):Z:=(x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def perms : List (List Nat):=let s:List Nat:=[1,2,3,4];s.flatMap (fun x=>(s.filter (fun y=>y != x)).flatMap (fun y=>(s.filter (fun z=>z != x && z != y)).map (fun z=>[x,y,z,10-x-y-z])))
def wins : List Nat→List E
 | [x,y,z,w]=>[(0,x),(0,y),(z,0),(w,0),(x,y),(z,w),(y,z),(y,w),(x,z),(w,x)]
 | _=>[]
def typ (L:List E) (v:Nat):Nat:=match (List.range 5).filter (fun j=>L.contains (v,j)) with
 | [a,b]=>color v (a,b) | _=>3
def sign (L:List E):Int:=if (L.filter (fun e=>decide (e.1<e.2))).length%2==0 then 1 else -1
def loc (a v z:Nat):Z:=let A:Int:=if a==1 then 1 else if a==2 then -1 else 0;let T:Int:=if a==0 then 2 else -1;let s:Int:=if v%2==z then 1 else -1;(3*A-s*T,-2*s*T)
def pack (B:Int) (L:List E):Z:=(List.range 5).foldl (fun h v=>let a:=typ L v;cmul h (addZ (loc a v 0) (scale (B^(2^v:Nat)) (loc a v 1)))) (sign L,0)
def total (B:Int):Z:=perms.foldl (fun z p=>addZ z (pack B (wins p))) (0,0)
def target (B:Int):Z:=scale 5184 (edges.foldl (fun h e=>let w:=phase e.1 e.2;let n:Nat:=2^e.1+2^e.2; addZ h (addZ (scale (B^n) (unit3 w)) (scale (B^(31-n)) (unit3 ((3-w)%3))))) (2*(1+B^31),0))
theorem actual_vertex : total (2^24)=target (2^24):=by decide
#print axioms actual_vertex
end LQG.Geometry.SimplexFlatVertex
