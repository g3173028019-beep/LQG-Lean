import Std
namespace LQG.SpinFoam.CurvedStarFaceOrders
private def fact : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fact n
private def comps : List (Nat×Nat×Nat) := (List.range 6).flatMap fun a => (List.range 6).filterMap fun b =>
 let c:=5-a-b; if 0<a ∧ 0<b ∧ 0<c ∧ a+b+c=5 then some (a,b,c) else none
private def deg (c : Nat×Nat×Nat) := fact c.1 * fact c.2.1 * fact c.2.2
private def faceCount (n : Nat) := ((comps.filter (fun s=>deg s==n)).map (fun s=>120/deg s)).sum
theorem triangleValences : faceCount 4=90 ∧ faceCount 6=60 ∧ comps.length=6 := by decide +kernel
private def ins (x : Nat) : List Nat→List (List Nat)
 | []=>[[x]]
 | a::t=>(x::a::t)::((ins x t).map (fun l=>a::l))
private def perms : List Nat→List (List Nat)
 | []=>[[]]
 | a::t=>(perms t).flatMap (ins a)
private def node (s : Nat) := if s<16 then s-1 else 45-s
private def zeros : List (Nat×Nat) := [(15,29),(16,29),(28,29),(1,15),(13,15),(0,28),(0,16),(13,14),(1,14),(0,14)]
private def nz (a b : Nat) := !(zeros.contains (min a b,max a b))
private def count : List Nat→Nat
 | [i,j,k,l,_] =>
   let s:=2^i; let t:=s+2^j; let u:=t+2^k; let v:=u+2^l
   let a:=node s; let b:=node t; let c:=node u; let d:=node v
   ([nz a b && nz c d,nz a c && nz b d,nz a d && nz b c].filter id).length
 | _=>0
private def cover := (perms [0,1,2,3,4]).map count
theorem oppositeAxisCover : cover.length=120 ∧ (cover.filter (·==1)).length=8 ∧ (cover.filter (·==2)).length=44 ∧ (cover.filter (·==3)).length=68 := by decide +kernel
#print axioms triangleValences
#print axioms oppositeAxisCover
end LQG.SpinFoam.CurvedStarFaceOrders
