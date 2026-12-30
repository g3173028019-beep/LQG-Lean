import Init.Grind
/-! Transfer of genuine higher-spin quadrupoles when the temporal pin and
the exact fundamental polar frame remove the fundamental flat winding. -/
namespace LQG.Continuum.HanPolarQuadrupoleWinding
theorem quad_trace (j2 : Rat) :
    (3/2)*(j2*(3*j2-1)/15-(j2/3)^2)=j2*(4*j2-3)/30 := by grind
theorem half_trace : (3/4:Rat)*(4*(3/4)-3)/30=0 := by decide +kernel
theorem one_spin : (2:Rat)*(4*2-3)/(15*(2+3)^2)=2/75 := by decide +kernel
def h (a b : Nat) : Int :=
  if a==b then 36 else if a/2==b/2 then 4 else 1
def X : Int := 2^64
def du (j : Nat) := if j==1 then 1 else if j==2 then 5 else 25
def p (j k : Nat) : Int :=
  h (2*j) (2*k)*X^25+h (2*j) (2*k+1)*X^(25-du k)
  +h (2*j+1) (2*k)*X^(25+du j)+h (2*j+1) (2*k+1)*X^(25+du j-du k)
def m2 (j k : Nat) : Int := p j 1*p 1 k+p j 2*p 2 k+p j 3*p 3 k
def pack : Int :=
  (([1,2,3]:List Nat).map fun j=> (([1,2,3]:List Nat).map fun k=>m2 j k*m2 k j).sum).sum
theorem actual_quad_ring : ((pack+X^100/2)/X^100)%X=84460536 := by decide +kernel
theorem four_weight : (84460536:Rat)/48^8=391021/130459631616 := by decide +kernel
theorem maximal_symbol : (80+4+4:Rat)/48^2=11/288 := by decide +kernel
#print axioms quad_trace
#print axioms actual_quad_ring
#print axioms maximal_symbol
end LQG.Continuum.HanPolarQuadrupoleWinding
