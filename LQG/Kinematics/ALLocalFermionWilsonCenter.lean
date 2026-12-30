import LQG.Kinematics.ALLocalFermionWilsonSewing
/-! Centre twists of actual fundamental routes and the
number-preserving alternative at a singly occupied anchor:
forward plus reverse equals the scalar Wilson trace (Cayley
identity of SU₂). A globally nontrivial sign is accumulated
by a finite product of local gauge-invariant fermionic hops. -/
namespace LQG.Kinematics.LocalFermionWilson
open Lean.Grind
variable {R X:Type}[CommRing R]
def mulSign (b:Bool)(A:Mat R):Mat R:=fun i j=>if b then -(A i j) else A i j
def signs:List (X×Bool×Mat R)→Bool | []=>false | (_,b,_)::xs=>b^^signs xs
def original:List (X×Bool×Mat R)→List (X×Mat R):=List.map (fun e=>(e.1,e.2.2))
def twist:List (X×Bool×Mat R)→List (X×Mat R):=List.map (fun e=>(e.1,mulSign e.2.1 e.2.2))
theorem insertSign (b c:Bool)(A B:Mat R):
 prod (mulSign b A) (mulSign c B)=mulSign (b^^c) (prod A B):=by
 funext i j;cases b <;>cases c <;>simp [prod,mulSign,sum] <;>grind
theorem active_path (xs:List (X×Bool×Mat R))(A:Mat R)(b:Bool):
 pathProd (twist xs) (mulSign b A)=mulSign (signs xs^^b) (pathProd (original xs) A):=by
 induction xs generalizing A b with
 | nil=>cases b <;>rfl
 | cons e xs ih=>
  obtain ⟨q,c,U⟩:=e
  change pathProd (twist xs) (prod (mulSign c U) (mulSign b A))=mulSign ((c^^signs xs)^^b) (pathProd (original xs) (prod U A))
  rw [insertSign,ih]
  cases c <;>cases b <;>cases signs xs <;>rfl
def adjugate (U:Mat R):Mat R
 | false,false=>U true true | false,true=> -(U false true)
 | true,false=> -(U true false) | true,true=>U false false
def det (U:Mat R):R:=U false false*U true true-U false true*U true false
theorem inverse_for_spin (U:Mat R)(h:det U=1):
 prod U (adjugate U)=eye ∧ prod (adjugate U) U=eye:=by
 dsimp [det] at h
 constructor <;>funext i j <;>cases i <;>cases j <;>simp [sum,prod,adjugate,eye] <;>grind
theorem forward_plus_reverse (U:Mat R)(i j:Bool):
 U i j+adjugate U i j=tr U*(eye i j:R):=by
 cases i <;>cases j <;>simp [adjugate,tr,eye] <;>grind
#print axioms active_path
#print axioms forward_plus_reverse
end LQG.Kinematics.LocalFermionWilson
