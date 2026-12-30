import Std
namespace LQG.Geometry.KuhnMatterCurvature
structure P where
 x:Int
 y:Int
 z:Int
 deriving BEq, DecidableEq
def add (a b:P):P:=⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def o:P:=⟨0,0,0⟩
def ex:P:=⟨1,0,0⟩
def ey:P:=⟨0,1,0⟩
def ez:P:=⟨0,0,1⟩
def di:P:=⟨1,1,1⟩
def seeds:List P:=[⟨-1,-1,-1⟩,⟨-1,-1,0⟩,⟨-1,0,-1⟩,⟨-1,0,0⟩,⟨0,-1,-1⟩,⟨0,-1,0⟩,⟨0,0,-1⟩,o]
def orders:List (P×P):=[(ex,ey),(ex,ez),(ey,ex),(ey,ez),(ez,ex),(ez,ey)]
def centres (e:P):List P:=seeds.flatMap fun c => orders.filterMap fun k =>
 let v:=add c k.1
 let w:=add v k.2
 let z:=add c di
 let vs:List P:=[c,v,w,z]
 if vs.contains o && vs.contains e then some (add (add c v) (add w z)) else none
def readAxis (a b e t:P):Int:=((a.y-b.y)*e.z-(a.z-b.z)*e.y)*t.x+((a.z-b.z)*e.x-(a.x-b.x)*e.z)*t.y+((a.x-b.x)*e.y-(a.y-b.y)*e.x)*t.z
def total (e t:P):List P→Int
 | []=>0
 | a::l=>(l.map (fun b=>(readAxis a b e t)^2)).sum+total e t l
def row (e:P):List Int:=[ex,ey,ez,add ex ey,add ex ez,add ey ez].map fun t=>total e t (centres e)
theorem axis : row ex=[0,72,72,72,72,72] := by decide +kernel
theorem face : row (add ex ey)=[16,16,16,0,32,32] := by decide +kernel
theorem body : row di=[72,72,72,72,72,72] := by decide +kernel
#print axioms axis
#print axioms body
end LQG.Geometry.KuhnMatterCurvature
