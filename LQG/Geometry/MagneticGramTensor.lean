import Std
/-! Universal sixth-degree Gram coefficient certificate, using anti-Hermitian L=-iJ. Different legs commute. Each leg has at most two local factors. -/
namespace LQG.Geometry.MagneticGramTensor
abbrev Term:=Int×List Nat
abbrev P:=List Term
def axis (a i:Nat):P:=[(1,[3*a+i])]
def mul (p q:P):P:=p.flatMap (fun (c,u)=>q.map (fun (d,v)=>(c*d,u++v)))
def neg (p:P):P:=p.map (fun (c,u)=>(-c,u))
def bond (a b:Nat):P:=(List.range 3).flatMap (fun i=>mul (axis a i) (axis b i))
def m3 (a b c:P):P:=mul (mul a b) c
def q:P:=([(0,1,2),(1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2)] : List (Nat×Nat×Nat)).flatMap (fun (i,j,k)=>let t:=m3 (axis 0 i) (axis 1 j) (axis 2 k);if (i+1)%3=j then t else neg t)
def right:P:=let x:=bond 0 1;let y:=bond 1 2;let z:=bond 2 0;let a:=bond 0 0;let b:=bond 1 1;let c:=bond 2 2;m3 a b c++m3 x y z++m3 z y x++neg (m3 c x x)++neg (m3 a y y)++neg (m3 b z z)++mul a y++mul y z++mul y x
def atLeg (l:Nat) (w:List Nat):List Nat:=(w.filter (fun i=>i/3==l)).map (·%3)
def valid (p:P):Bool:=p.all (fun (_,w)=>w.all (·<9) && (List.range 3).all (fun l=>(atLeg l w).length≤2))
def localWord : List Nat→List (Nat×Int)
 | []=>[(0,2)]
 | [a]=>[(1+a,2)]
 | [a,b]=>[(4+3*min a b+max a b,1)]++(if a=b then [] else [(1+(3-a-b),if (a+1)%3=b then 1 else -1)])
 | _=>[]
def expansion (p:Term):List (Nat×Int):=(localWord (atLeg 0 p.2)).flatMap (fun (a,g)=>(localWord (atLeg 1 p.2)).flatMap (fun (b,h)=>(localWord (atLeg 2 p.2)).map (fun (c,j)=>(a+13*b+169*c,p.1*g*h*j))))
def packed (p:P):Int := ((p.flatMap expansion).map (fun e=>e.2*(Int.ofNat (1 <<< (16*e.1))))).sum
def variation (p:P):Nat := ((p.flatMap expansion).map (fun e=>e.2.natAbs)).sum
set_option maxRecDepth 30000
set_option maxHeartbeats 6500000
theorem six_grasp : valid (mul q q)=true ∧ valid right=true ∧ variation (mul q q)+variation right<65536 ∧ packed (mul q q)=packed right := by decide
#print axioms six_grasp
end LQG.Geometry.MagneticGramTensor
