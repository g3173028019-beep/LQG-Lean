import Std
namespace LQG.Canonical.GowdyPairs
open Lean.Grind Std
variable {R:Type}[Field R]
/-- Wronskian inversion applied separately to real and imaginary parts at the initial time. -/
theorem extract(u v du dv A B q p:R)(hq:q=A*u+B*v)(hp:p=A*du+B*dv):u*p-du*q=(u*dv-du*v)*B:=by have a:=congrArg (fun z:R=>u*z) hp;have b:=congrArg (fun z:R=>du*z) hq;grind
/-- Geometric mean n=q/(1−q) and variance q/(1−q)^2. -/
theorem geometric(q n:R)(e:(1-q)*n=q):(1-q)^2*(n^2+n)=q:=by
 have a:=congrArg (fun z:R=>z^2) e;have b:=congrArg (fun z:R=>z*(1-q)) e;grind
/-- The full number counts TWO quanta, so its k± pair's variance is multiplied by four. -/
theorem count2(m n:R):(2*m-2*n)^2=4*(m-n)^2:=by grind
def fac:Nat→Nat | 0=>1 | n+1=>fac n*(n+1)
def rise(k:Nat):Nat→Nat | 0=>1 | n+1=>rise k n*(k+n+1)
/-- Finite product underlying the exact Laplace/Beta moments of max of independent exponential clocks. -/
theorem beta(k n:Nat):fac k*rise k n=fac (k+n):=by
 induction n with
 | zero=>simp [rise]
 | succ n ih=>rw [rise,←Nat.mul_assoc,ih,show k+(n+1)=(k+n)+1 by omega,fac]
#print axioms extract
#print axioms geometric
#print axioms beta
end LQG.Canonical.GowdyPairs
