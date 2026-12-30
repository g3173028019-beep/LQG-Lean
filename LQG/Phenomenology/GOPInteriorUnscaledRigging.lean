import Std
/-! Finite congruence identities behind the original GOP interior
unscaled/scaled zero-energy spectral-density relation. The infinite
Coulomb-transfer proof is analytical. -/
namespace LQG.Phenomenology.GOPInteriorUnscaledRigging
open Std Lean.Grind
variable {R : Type} [Field R]

theorem exact_congruence_diagonal (mu mi b sigma z : R) (h:mu*mi=1) :
    mi*(mu*(b-sigma)-z)=b-sigma-mi*z := by
  have he : mi*(mu*(b-sigma)-z)=(mu*mi)*(b-sigma)-mi*z := by grind
  rw [he,h]
  grind

theorem resolvent_source_factor (m mi u f : R) (h:m*mi=1) :
    m*(mi*u*f)=u*f := by
  have hh : m*(mi*u*f)=(m*mi)*u*f := by grind
  rw [hh,h]
  grind

theorem coulomb_coefficient (r : Rat) (h:r=1) :
    (1/(4*r*r))*(4*r)=1 := by rw [h]; decide +kernel

theorem inverse_factor_pair (a b x : R) :
    a*(x*b)=(a*b)*x := by grind

end LQG.Phenomenology.GOPInteriorUnscaledRigging
#print axioms LQG.Phenomenology.GOPInteriorUnscaledRigging.resolvent_source_factor
