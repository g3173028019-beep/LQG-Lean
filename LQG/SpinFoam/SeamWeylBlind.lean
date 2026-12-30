import Std
namespace LQG.SpinFoam.SeamWeylBlind
private structure V where
  t : Int
  x : Int
  y : Int
  z : Int
private def left : List V := [⟨0,0,0,32⟩,⟨0,0,32,32⟩,⟨-9,96,160,224⟩,⟨-9,64,160,224⟩]
private def right : List V := [⟨0,0,0,-32⟩,⟨0,0,-32,-32⟩,⟨-9,96,128,192⟩,⟨-9,64,128,192⟩]
private def row (p q : V) : List Int :=
  let x:=p.t*q.x-p.x*q.t
  let y:=p.t*q.y-p.y*q.t
  let z:=p.t*q.z-p.z*q.t
  let u:=p.y*q.z-p.z*q.y
  let v:=p.z*q.x-p.x*q.z
  let w:=p.x*q.y-p.y*q.x
  [x*x-y*y-u*u+v*v,x*x+y*y-2*z*z-u*u-v*v+2*w*w,2*(x*y-u*v),2*(x*z-u*w),2*(y*z-v*w),2*(x*u-y*v),2*(x*u+y*v-2*z*w),2*(x*v+y*u),2*(x*w+z*u),2*(y*w+z*v)]
private def edges : List V → List (List Int)
  | []=>[]
  | x::t=>(t.map (row x)) ++ edges t
private def allRows := edges left ++ edges right
private def blind (r : List Int) : Bool := (9*r[3]! + 64*r[5]! == 0) && (-27*r[3]! + 64*r[6]! == 0)
private def minor := ([0,1,2,3,4,5,7,8] : List Nat).map fun i =>
  ([0,1,2,3,4,7,8,9] : List Nat).map fun j => (allRows[i]!)[j]!
private def piv : Nat → List (List Int) → List Int
  | 0,_=>[]
  | _+1,[]=>[]
  | n+1,h::t=>
    let a:=h.head!
    (a%101)::piv n (t.map fun v => v.tail.zipWith (fun x y=>(a*x-v.head!*y)%101) h.tail)
theorem bothTetrahedraBlind : allRows.length=12 ∧ allRows.all blind=true := by decide +kernel
theorem eightIndependentRows : piv 8 minor=[6,69,44,34,68,55,51,22] := by decide +kernel
#print axioms bothTetrahedraBlind
#print axioms eightIndependentRows
end LQG.SpinFoam.SeamWeylBlind
