import LQG.Continuum.ClockSortedStateTail
/-! Sharpness of the integer-state closure theorem. Add K genuine
equal-multiplicity-one UV modes at an individual weight x with Kx=d.
Their first trace is exactly d; the (r+1)-th trace is d*x^r.
No zero-energy continuum states are implicitly introduced. -/
namespace LQG.Continuum.ClockDust
open Std Lean.Grind SpectralTail
attribute [local instance] Semiring.natCast
variable {R:Type}[CommRing R]
theorem repeated (x:R)(n p:Nat):totalPower p (List.replicate n x)=(n:R)*x^p:=by
 induction n with
 | zero=>simp only [List.replicate_zero,totalPower,Semiring.natCast_zero];grind
 | succ n h=>simp only [List.replicate_succ,totalPower,Semiring.natCast_succ,h];grind
theorem combined (xs ys:List R)(p:Nat):totalPower p (xs++ys)=totalPower p xs+totalPower p ys:=by
 induction xs with
 | nil=>simp only [List.nil_append,totalPower];grind
 | cons x t ih=>simp only [List.cons_append,totalPower,ih];grind
theorem finite_dust (L:List R)(d x:R)(k:Nat)(normal:(k:R)*x=d)(r:Nat):
 totalPower (r+1) (L++List.replicate k x)= totalPower (r+1) L+d*x^r:=by
 rw [combined,repeated,Semiring.pow_succ];grind
theorem optimal_exponent (k:Nat)(x:R)(r:Nat):
 totalPower (r+1) ((List.replicate (k+k) x).drop k)=(k:R)*x^(r+1):=by simp [List.drop_replicate,repeated]
#print axioms finite_dust
#print axioms optimal_exponent
end LQG.Continuum.ClockDust
