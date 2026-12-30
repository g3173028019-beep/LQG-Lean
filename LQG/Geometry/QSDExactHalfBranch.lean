namespace LQG.Geometry.QSDExactHalfBranch
open Lean.Grind
variable {R : Type} [CommRing R]
theorem roots (t x : R) :
 (4*x-t)*(4*x-3*t)=16*x^2-16*t*x+3*t^2 := by grind
theorem norm_sum (a b : R) : 3*a*a-6*a*b+3*b*b=3*(a-b)^2 := by grind
theorem mults (n : Nat) : 2*n + (n+1-1) = 3*n := by omega
theorem solution_bound (n : Nat) (h:n>0) : 6*(3*n)-(n+1)=17*n-1 := by omega
#print axioms roots
#print axioms norm_sum
end LQG.Geometry.QSDExactHalfBranch
