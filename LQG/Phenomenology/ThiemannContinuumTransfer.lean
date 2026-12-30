import Std
/-! Cross-extension scalar-continuum transfer on the original tape.
Clock phases give both the true diagonal δ coefficient and the
principal-value residue. The high-frequency continuum versus the
opposite-sign spacing-two tower use geometric expansions with strictly
different alternating signs but the same leading squared amplitude. -/
namespace LQG.Phenomenology.TRContinuumTransfer
open Std Lean.Grind
variable {R:Type} [Field R]

theorem matching_phase (cf sf ci si t:R):
    (cf*ci+sf*si*t*t)^2+((cf*si-sf*ci)*t)^2=
    (cf*cf+sf*sf*t*t)*(ci*ci+si*si*t*t) :=by grind

def poly (x:R):Nat→R
  | 0=>0
  | n+1=>poly x n+x^n

theorem all_orders (x:R)(n:Nat):(1-x)*poly x n=1-x^n:=by
  induction n with
  | zero=>rw [poly,Semiring.pow_zero];grind
  | succ n ih=>rw [poly,Semiring.pow_succ];grind

/-- Exact finite expansion with its retained remainder, for both
real spectral signs. x=l²/R²; no unexplained alternating sign in the
projected negative amplitudes. -/
theorem switch_signs (x C D:R)(pc:(1-x)*C=1)(nc:(1+x)*D=1)(n:Nat):
    C=poly x n+x^n*C ∧ D=poly (-x) n+(-x)^n*D :=by
  have p:=all_orders x n
  have m:=all_orders (-x) n
  constructor <;> grind

/-- k and a use the same original energy |H|=frequency² but aⱼ has
spacing two. The factor eight in the individual Born weight therefore
matches the factor four in the integrated continuum weight. -/
theorem ultraviolet_balance (M2 sin2 π2 p n:R)(nonzero:π2≠0)
    (cont:π2*p=4*sin2*M2)(disc:π2*n=8*sin2*M2):
    n=2*p:=by grind
end LQG.Phenomenology.TRContinuumTransfer
#print axioms LQG.Phenomenology.TRContinuumTransfer.switch_signs
#print axioms LQG.Phenomenology.TRContinuumTransfer.matching_phase
