import Lean
namespace LQG.SpinFoam.DegenerateCGOffset
open Lean.Grind
/-- c=a+b−2s and the third magnetic slot is c−k. -/
theorem offset_of_weight (a b c i j k s : Nat) (hc : a+b=c+2*s) (hk : k≤c)
    (h : (2*(i:Int)-(a:Int))+(2*(j:Int)-(b:Int))+(2*((c-k:Nat):Int)-(c:Int))=0) :
    i+j=k+s := by omega
/-- Without evaluating any of the CG probabilities, every term in a fixed external magnetic slot has this identical limiting pole product. -/
theorem pole_product {K : Type} [CommRing K] (p pb : K) (i j k s : Nat) (h : i+j=k+s) :
    p^(i+1)*p^(j+1)*pb^(k+1)=p^(s+1)*(p*pb)^(k+1) := by
  have E : (i+1)+(j+1)=(s+1)+(k+1) := by omega
  rw [←Semiring.pow_add, E, Semiring.pow_add, CommSemiring.mul_pow]
  grind only
#print axioms offset_of_weight
#print axioms pole_product
end LQG.SpinFoam.DegenerateCGOffset
