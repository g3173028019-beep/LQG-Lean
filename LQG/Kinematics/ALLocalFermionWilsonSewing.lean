import Std.Tactic
/-! Local SU(2) fundamental fermion hops on arbitrary actual
sites; antisymmetric two-fermion wave on ordered mode pairs,
not distinguishable carriers. Create a determinant at p, move
one particle around any subdivided loop while the other remains
at p, then recombine: the exact vacuum/determinant coefficient
is the full fundamental Wilson trace. -/
namespace LQG.Kinematics.LocalFermionWilson
open Lean.Grind
variable {R X:Type}[CommRing R][DecidableEq X]
abbrev Mat (R:Type):=Bool→Bool→R
def sum (f:Bool→R):R:=f false+f true
def eps:Bool→Bool→R | false,true=>1 | true,false=> -1 | _,_=>0
def eye:Mat R:=fun a b=>if a=b then 1 else 0
def prod (A B:Mat R):Mat R:=fun a b=>sum fun j=>A a j*B j b
def tr (A:Mat R):R:=A false false+A true true
def col (A:Mat R)(a b:Bool):R:=sum fun j=>A b j*eps a j
abbrev Wave (X R:Type):=X→Bool→X→Bool→R
def pair (p:X):Wave X R:=fun x a y b=>if x=p ∧ y=p then eps a b else 0
def mixed (p q:X)(A:Mat R):Wave X R:=fun x a y b=>
 if x=p ∧ y=q then col A a b else if x=q ∧ y=p then -(col A b a) else 0
def scale (c:R)(F:Wave X R):Wave X R:=fun x a y b=>c*F x a y b
/-- dΓ(|t><s| ⊗ U) in exterior coefficients, moving either
occupied slot while retaining the antisymmetry of the wave. -/
def hop (s t:X)(U:Mat R)(F:Wave X R):Wave X R:=fun x a y b=>
 (if x=t then sum (fun i=>U a i*F s i y b) else 0)+
 (if y=t then sum (fun i=>U b i*F x a s i) else 0)
theorem first (p q:X)(neq:q≠p)(U:Mat R):hop p q U (pair p)=mixed p q U:=by
 funext x a y b
 by_cases xp:x=p <;>by_cases xq:x=q <;>by_cases yp:y=p <;>by_cases yq:y=q <;>
  cases a <;>cases b <;>simp_all [hop,pair,mixed,col,sum,eps] <;>grind
theorem middle (p q k:X)(qp:q≠p)(kp:k≠p)(kq:k≠q)(V U:Mat R):
 hop q k V (mixed p q U)=mixed p k (prod V U):=by
 funext x a y b
 by_cases xp:x=p <;>by_cases xk:x=k <;>by_cases yp:y=p <;>by_cases yk:y=k <;>
  simp_all [hop,mixed,col,prod,sum] <;>grind
theorem close (p q:X)(neq:q≠p)(V U:Mat R):hop q p V (mixed p q U)=scale (tr (prod V U)) (pair p):=by
 funext x a y b
 by_cases xp:x=p <;>by_cases yp:y=p <;>cases a <;>cases b <;>
  simp_all [hop,mixed,col,prod,sum,scale,tr,pair,eps] <;>grind
def run (q:X):List (X×Mat R)→Wave X R→Wave X R
 | [],F=>F
 | (k,U)::xs,F=>run k xs (hop q k U F)
def pathProd:List (X×Mat R)→Mat R→Mat R
 | [],U=>U | (_,V)::xs,U=>pathProd xs (prod V U)
def last (q:X):List (X×Mat R)→X | []=>q | (k,_)::xs=>last k xs
def clear (p q:X):List (X×Mat R)→Prop
 | []=>q≠p | (k,_)::xs=>q≠p ∧ k≠p ∧ k≠q ∧ clear p k xs
theorem follow (p q:X)(steps:List (X×Mat R))(h:clear p q steps)(U:Mat R):
 run q steps (mixed p q U)=mixed p (last q steps) (pathProd steps U) ∧ last q steps≠p:=by
 induction steps generalizing q U with
 | nil=>exact ⟨rfl,h⟩
 | cons e xs ih=>obtain ⟨k,V⟩:=e
                 obtain ⟨qp,kp,kq,remaining⟩:=h
                 dsimp only [run,last,pathProd];rw [middle _ _ _ qp kp kq]
                 exact ih k remaining _
theorem whole_closed_path (p q:X)(steps:List (X×Mat R))(clearance:clear p q steps)(qp:q≠p)(firstU lastU:Mat R):
 hop (last q steps) p lastU (run q steps (hop p q firstU (pair p)))=
 scale (tr (prod lastU (pathProd steps firstU))) (pair p):=by
 rw [first _ _ qp]
 obtain ⟨m,a⟩:=follow p q steps clearance firstU
 rw [m,close _ _ a]
#print axioms first
#print axioms middle
#print axioms close
#print axioms whole_closed_path
end LQG.Kinematics.LocalFermionWilson
