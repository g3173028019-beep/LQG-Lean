import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GowdySchemeAInitialSpectralData

/-! Exact on-shell and first-row matrix measure identities.
The companion constructs the genuine initial-fibre spectral
representation of the original all-mode constraint and its
actual physical data norm without postulating joint AC. -/
section Ring
variable {R : Type} [CommRing R]

/-- At the genuine clock shell, a multiplier λ is determined by
the physical D coordinate; this is the on-shell test identity. -/
theorem shell_multiplier (gamma2 lam D : R)
    (h : 2*gamma2*lam+D^2=0) :
    2*gamma2*lam = -D^2 := by grind

/-- Initial block first and second moments: the offsite source
contributes an actual extra link square, not a repeated Fock
onsite product. -/
theorem initial_two_component_norm (a b c : R) :
    (b+c)^2+a^2=b^2+2*b*c+c^2+a^2 := by grind

/-- Exact recurrence difference of two weak volume rows. -/
theorem next_row_difference (a p q r s t u : R)
    (h1 : a*p+q+r+t=0) (h2 : a*p+q+s+u=0) :
    r-s=u-t := by grind

/-- Weak uniqueness induction uses scalar nonzero original link,
not division by an unbounded onsite Fock matrix. -/
theorem next_row_unique (a ai u v : R)
    (h : a*u=a*v) (ha : ai*a=1) :
    u=v := by grind

end Ring

#print axioms shell_multiplier
#print axioms initial_two_component_norm
#print axioms next_row_difference
end LQG.Phenomenology.GowdySchemeAInitialSpectralData
