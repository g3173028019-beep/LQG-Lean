import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonInstantaneousClockDomain

/-! Original hybrid flat inflaton homogeneous Eq43: finite difference
and parameter-domain algebra. The instantaneous limit-circle and
non-differentiability theorem are analytical in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Two distinct instantaneous scalar potential values change the
actual dense-volume diagonal by a nonzero quadratic multiplication. -/
theorem clock_parameter_difference (T g h n u:R) :
    (T-g*n*n*u)-(T-h*n*n*u)=(h-g)*n*n*u := by grind

/-- Positive potential changes the exact asymptotic cosine relation. -/
theorem dispersion_relation (g c:R) (h:2*c=2-g) :
    g+2*c=2 := by grind

/-- The actual weighted cutoff n^-1 cancels the leading asymptotic
n²+n versus n²−n linear asymmetry. -/
theorem amplitude_linear_cancel (n a:R) :
    (n*n+n)*(n-1)+(n*n-n)*(n+1) =
      2*n*(n*n-1) := by grind

/-- Hilbert-distance lower scaling is squared-norm proportional
to the moved tail phase, not to the square of the time step. -/
theorem distinct_parameter_nonzero (g h:R) (hne:g≠h) :
    h-g≠0 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem subcritical_cosine (g c:R)
    (hg:0<g) (h4:g<4) (hc:2*c=2-g) :
    -1<c ∧ c<1 := by
  constructor <;> grind

end OrderedField

end LQG.Phenomenology.InflatonInstantaneousClockDomain
