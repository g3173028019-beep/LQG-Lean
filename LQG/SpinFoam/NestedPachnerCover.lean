import Std
namespace LQG.SpinFoam.NestedPachnerCover
abbrev Pair:=Nat×Nat
private def ins (x : Nat) : List Nat→List (List Nat)
  | []=>[[x]]
  | a::t=>(x::a::t)::((ins x t).map (fun l=>a::l))
private def perms : List Nat→List (List Nat)
  | []=>[[]]
  | a::t=>(perms t).flatMap (ins a)
def orders := (perms [0,1,2,3,4]).flatMap (fun x=>if x.head?==some 0 then [x,x,x,x] else [x])
private def spokes : List Nat→List Pair
  | [h,a,b,c,d]=>[(h,a),(h,b),(h,c),(h,d)]
  | _=>[]
private def rims : List Nat→List Pair
  | [_,a,b,c,d]=>[(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]
  | _=>[]
private def selected : List Nat→List Pair
  | [_,a,b,c,d]=>[(a,b),(c,d)]
  | _=>[]
private def rows : List Nat→List (Nat×Pair)
  | [h,a,b,c,d]=>
    if h=0 then [(c,(a,b)),(d,(a,b)),(a,(c,d)),(b,(c,d))]
    else if a=0 ∨ b=0 then [(c,(a,b)),(d,(a,b)),((if a=0 then b else a),(c,d)),(h,(c,d))]
    else [(a,(c,d)),(b,(c,d)),((if c=0 then d else c),(a,b)),(h,(a,b))]
  | _=>[]
private def both (v : Nat×Pair) : List Pair :=
  let xs:=([0,1,2,3,4] : List Nat).filter (fun n=>(n != v.1)&&(n != v.2.1)&&(n != v.2.2))
  match xs with
  | [a,b]=>[v.2,(a,b)]
  | _=>[]
private def matchesOf (l : List Nat) := (rows l).flatMap both
private def hits (f : List Nat→List Pair) (i j : Nat) := (orders.flatMap f).countP (fun p=>((p.1==i)&&(p.2==j))||((p.1==j)&&(p.2==i)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem puncturedCounts : orders.length=192 ∧ (hits spokes 0 1,hits spokes 1 2)=(120,48) ∧ (hits rims 0 1,hits rims 1 2)=(72,144) ∧ (hits selected 0 1,hits selected 1 2)=(24,48) ∧ (hits matchesOf 0 1,hits matchesOf 1 2)=(192,128) := by decide +kernel
-- The two representatives suffice by covariance under relabelling 1,2,3,4.
theorem distributedPowers : (225-450-207:Int)= -432 ∧ (90-300-132-90:Int)= -432 := by decide +kernel
private def base : List Nat := [1,2,3,4]
private def slab (p q : Nat) := base.map (fun i=>p::q::(base.filter (fun j=>j != i)))
def cells := slab 0 5 ++ slab 5 6 ++ [6::base]
private def inc (f : List Nat) := cells.countP (fun c=>f.all (fun i=>c.contains i))
private def pairs := base.flatMap (fun i=>(base.filter (fun j=>decide (i<j))).map (fun j=>(i,j)))
theorem actualNestedIncidence : cells.length=9 ∧ cells.countP (fun c=>decide (4≤(c.filter (fun i=>decide (i≤4))).length))=5 ∧ base.map (fun i=>inc [0,5,i])=[3,3,3,3] ∧ base.map (fun i=>inc [5,6,i])=[3,3,3,3] ∧ pairs.map (fun e=>inc [5,e.1,e.2])=[4,4,4,4,4,4] ∧ pairs.map (fun e=>inc [6,e.1,e.2])=[3,3,3,3,3,3] := by decide +kernel
#print axioms puncturedCounts
#print axioms actualNestedIncidence
end LQG.SpinFoam.NestedPachnerCover
