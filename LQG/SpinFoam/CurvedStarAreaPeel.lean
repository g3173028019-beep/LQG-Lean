import Std
namespace LQG.SpinFoam.CurvedStarAreaPeel
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
private def m (u : Nat) := u%15+1
private def adj (u v : Nat) : Bool :=
 let a:=m u; let b:=m v; let c:=Nat.land a b
 if decide (u<15)==decide (v<15) then c==a || c==b else c==0
private def es := (List.range 30).flatMap fun u => ((List.range 30).filter (fun v=>decide (u<v) && adj u v)).map (fun v=>(u,v))
private def tris := es.flatMap fun (u,v) => ((List.range 30).filter (fun w=>decide (v<w) && adj u w && adj v w)).map (fun w=>(u,v,w))
private def b (u i : Nat) : Int := let a:=Int.ofNat ((m u/2^i)%2); if u<15 then a else -a
private def s (u v : Nat) : Int :=
 let a:=b u 0-b v 0; let x:=b u 1-b v 1-3*a; let y:=b u 2-b v 2-5*a; let z:=b u 3-b v 3-7*a
 1024*(x*x+y*y+z*z)-81*a*a
private abbrev Row := List (Nat×Nat)
private abbrev D := Array (Nat×Nat)
private def rows : List Row :=
 let em := es.zipIdx.foldl (fun (a : Array (Nat×Int)) (q : (Nat×Nat)×Nat) => a.set! (30*q.1.1+q.1.2) (q.2,s q.1.1 q.1.2)) (Array.replicate 900 (150,0))
 tris.map fun (u,v,w) =>
   let a:=em[30*u+v]!; let b0:=em[30*u+w]!; let c:=em[30*v+w]!
   [(a.1,((b0.2+c.2-a.2)%5).toNat),(b0.1,((a.2+c.2-b0.2)%5).toNat),(c.1,((a.2+b0.2-c.2)%5).toNat)]
private def find (d : D) : Nat→Nat→Nat×Nat
 | 0,i => (i,1)
 | n+1,i => let q:=d[i]!; if q.1==i then (i,1) else let p:=find d n q.1; (p.1,(q.2*p.2)%5)
private def inv (c : Nat) := if c==2 then 3 else if c==3 then 2 else c
private def step (d : D) (r : Row) : D :=
 let rw := (r.filter (fun t=>t.2 != 0)).map fun t=>let p:=find d 151 t.1; (p.1,(p.2*t.2)%5)
 let keys := (rw.map Prod.fst).eraseDups.filter (· != 150)
 let rr : Row := (keys.map (fun k=>(k,((rw.filter (fun t=>t.1==k)).map Prod.snd).sum%5))).filter (fun t=>t.2 != 0)
 match rr with
 | [a] => d.set! a.1 (150,0)
 | [a,b0] => d.set! a.1 (b0.1,(5-(b0.2*inv a.2)%5)%5)
 | _ => d
private def check : Bool :=
 let rr:=rows; let d0:=((List.range 151).map (fun i=>(i,1))).toArray
 let d:=rr.foldl step (rr.foldl step d0)
 let live:=(List.range 150).filter (fun i=>(find d 151 i).1 != 150)
 rr.length==240 && es.length==150 && live==[6,106] && es[6]! == (0,14) && es[106]! == (15,29)
theorem physicalAreaTwoPassPeel : check=true := by decide +kernel
#print axioms physicalAreaTwoPassPeel
end LQG.SpinFoam.CurvedStarAreaPeel
