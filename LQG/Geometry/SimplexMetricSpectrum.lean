import Std
namespace LQG.Geometry.SimplexMetricSpectrum
abbrev E:=Nat×Nat
abbrev Z:=Int×Int
def edges : List E := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def apart (e p:E):Bool:=e.1 != p.1 && e.2 != p.1 && e.1 != p.2 && e.2 != p.2
def color (v:Nat) (e:E):Nat:=match (List.range 5).filter (fun i=>i != v) with
 | [p,q,r,s]=>if e==(p,q) || e==(r,s) then 0 else if e==(p,r) || e==(q,s) then 1 else 2
 | _=>0
def phase : Nat→Nat→Nat
 | 0,3=>1 | 1,4=>1 | 0,4=>2 | 1,3=>2 | _,_=>0
def signColor (v a:Nat):Nat:=if v%2==0 then a else (3-a)%3
theorem actual_transport : edges.all (fun e=>(edges.filter (apart e)).all (fun p=>(signColor e.1 (color e.1 p)+signColor e.2 (color e.2 p))%3==phase e.1 e.2))=true:=by decide
def unit3 : Nat→Z | 0=>(1,0) | 1=>(0,1) | _=>(-1,-1)
def addZ (u v:Z):Z:=(u.1+v.1,u.2+v.2)
def code (e:E):Nat→Nat
 | 0=>phase e.1 e.2
 | i+1=>if i==e.1 || i==e.2 then 3 else match (List.range 5).filter (fun k=>k != i && k != e.1 && k != e.2) with
   | [u,v]=>(3-phase u v)%3 | _=>3
def term (a b:Nat):Z:=if a==3 || b==3 then (0,0) else unit3 ((3+b-a)%3)
def gram (i j:Nat):Z:=edges.foldl (fun z e=>addZ z (term (code e i) (code e j))) (0,0)
def diagonal (i j:Nat):Z:=if i != j then (0,0) else if i==0 then (10,0) else (6,0)
theorem full_block : (List.range 6).all (fun i=>(List.range 6).all (fun j=>gram i j==diagonal i j))=true:=by decide
#print axioms actual_transport
#print axioms full_block
end LQG.Geometry.SimplexMetricSpectrum
