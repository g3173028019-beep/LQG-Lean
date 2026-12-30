import Std
namespace LQG.SpinFoam.CurvedStarPhysicalOrbit
private structure V where
 t : Int
 x : Int
 y : Int
 z : Int
 deriving Inhabited,DecidableEq
private def sub (a b : V) : V := ⟨a.t-b.t,a.x-b.x,a.y-b.y,a.z-b.z⟩
private def dp (a b : V) : Int := -a.t*b.t+a.x*b.x+a.y*b.y+a.z*b.z
private def us : List V := [⟨32,0,0,0⟩,⟨96,9,0,0⟩,⟨160,0,9,0⟩,⟨224,0,0,9⟩,⟨0,0,0,0⟩]
private def pairs {T : Type} : List T → List (T×T)
 | []=>[]
 | x::t=>t.map (fun y=>(x,y)) ++ pairs t
private def normals := (pairs us).map fun q=>sub q.1 q.2
private def data0 (a b : V) : Int×Int×Int :=
 let c:=dp a b
 (c,c*c-dp a a*dp b b,c*c)
private def bounded (q : V×V) : Bool :=
 let (_,n,d):=data0 q.1 q.2
 decide (0<d ∧ d<25000*n ∧ 2500*n<289*d)
private def crease (a b : Nat) := data0 (sub us[2]! us[a]!) (sub us[a]! us[b]!)
theorem rapidities : (pairs normals).length=45 ∧ (pairs normals).all bounded=true ∧ crease 1 3=(8111,1970973,65788321) ∧ crease 3 1=(8111,1970973,65788321) := by decide +kernel
private def pt (u : Nat) : V :=
 let bit:=fun i : Nat => let a:=Int.ofNat (((u%15+1)/2^i)%2); if u<15 then a else -a
 let a:=bit 0
 ⟨9*a,32*(bit 1-3*a),32*(bit 2-5*a),32*(bit 3-7*a)⟩
private def jet (i j : Nat) : V :=
 let a:=pt i; let b:=pt j; let r:=dp b b-dp a b; let s:=dp a a-dp a b
 ⟨-(r*a.t+s*b.t),r*a.x+s*b.x,r*a.y+s*b.y,r*a.z+s*b.z⟩
theorem fourAreaCoordinates : [jet 1 5,jet 3 5,jet 7 9,jet 8 12]=[⟨0,32768,0,0⟩,⟨0,0,32768,0⟩,⟨0,0,0,32768⟩,⟨-9216,-98304,0,-196608⟩] := by decide +kernel
#print axioms rapidities
#print axioms fourAreaCoordinates
end LQG.SpinFoam.CurvedStarPhysicalOrbit
