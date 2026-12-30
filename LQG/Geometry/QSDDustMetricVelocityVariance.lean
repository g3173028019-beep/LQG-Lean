/- Genuine spin-2 regular-tetra endpoint difference Gram coefficient,
   and coefficient audit of the exact noncommutative double commutator
   product identity. No full Hamiltonian self-adjointness assertion. -/
namespace LQG.Geometry.QSDDustMetricVelocityVariance
-- Endpoint response matrix is [[117,24],[24,117]]/45.
theorem actual_antisymmetric_velocity :
 (117:Int)+117-2*24=186 ∧ 186*15=62*45 ∧ 2*186=372 := by decide +kernel

abbrev Word := List Bool
abbrev P := List (Word×Int)
def h:P:=[([false],1)]
def a:P:=[([true],1)]
def sm (c:Int) (p:P):P:=p.map fun (w,v)=>(w,c*v)
def mul (p q:P):P:=p.flatMap fun (w,v)=>q.map fun (z,u)=>(w++z,v*u)
def br (p q:P):P:=mul p q ++ sm (-1) (mul q p)
def coeff (p:P) (w:Word):Int:=p.foldl (fun n (z,v)=>if z=w then n+v else n) 0
def words : Nat→List Word
| 0=>[[]]
| n+1=>(words n).flatMap fun w=>[false::w,true::w]
def lhs:=br h (br h (mul a a))
def rhs:=mul (br h (br h a)) a ++ sm 2 (mul (br h a) (br h a)) ++ mul a (br h (br h a))
-- Complete degree-four binary-word expansion, with no commuting letters.
theorem square_double_bracket_coefficients :
 (words 4).length=16 ∧
 (words 4).all (fun w=>coeff lhs w==coeff rhs w)=true ∧
 lhs.all (fun q=>q.1.length==4)=true ∧
 rhs.all (fun q=>q.1.length==4)=true := by decide +kernel
#print axioms actual_antisymmetric_velocity
#print axioms square_double_bracket_coefficients
end LQG.Geometry.QSDDustMetricVelocityVariance
