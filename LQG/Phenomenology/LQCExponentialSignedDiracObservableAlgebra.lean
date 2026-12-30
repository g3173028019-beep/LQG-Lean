import Std.Tactic

/-! Physical products after embedding in the measured two-sided
constraint band. No commutation between the observable and the
unknown high-volume Gram bias is assumed. -/
namespace LQG.Phenomenology.ExponentialSignedDiracObservableAlgebra
open Lean.Grind

/-- The exact product deficit is an ordered insertion of B=I−Z*Z.
Used for arbitrary physical operators and noncommuting measurements. -/
theorem inserted_bias {R : Type} [Ring R] (z h b k a : R) :
    z*h*(1-b)*k*a-z*(h*k)*a= -(z*h*b*k*a) := by grind

/-- Multiplicative actuation on a normalized coded physical input. -/
theorem action_defect {R : Type} [Ring R] (z h b x : R) :
    z*h*((1-b)*x)-(z*h)*x= -(z*h*b*x) := by grind

/-- For a positive spectral singular value s, the normalized
embedding is a contraction while the earlier synthesized raw
waveform uses a different factor. Denominators are kept explicit. -/
theorem metric_complement (s r k : Rat) (eqn : (s^2+r^2)*k=1) :
    s^2*k=1-r^2*k := by grind

/-- Resolvent difference on a common finite spectral band.  Before
the positive integral for the odd square-root filter the Lipschitz
constant is 1/(r²+t²), not 1/r² independent of t. -/
theorem resolvent_difference {R : Type} [Ring R] (a b invA invB : R)
    (ha : invA*a=1) (hb : b*invB=1) :
    invA-invB=invA*(b-a)*invB := by
  calc
    _=invA*(b*invB)-(invA*a)*invB := by rw [ha,hb]; grind
    _=_ := by grind

/-- Sum over a finite collection of incompatible relational
outcomes should not be multiplied as if each effect were a PVM.
Only linear normalization plus the genuine failure event is exact. -/
theorem normalized_failure {R : Type} [Ring R] (z a p : R) :
    z*p*a+z*(1-p)*a+(1-z*a)=1 := by grind

end LQG.Phenomenology.ExponentialSignedDiracObservableAlgebra
