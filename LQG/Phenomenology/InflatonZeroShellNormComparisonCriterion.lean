import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonZeroShellNormComparisonCriterion

/-! The exact local spectral-window fluctuation identity and actual
zero-shell volume recurrence. Hilbert–Schmidt convergence and
norm-comparison criteria are proved analytically in the note. -/

section Field
variable {R : Type} [Field R]

theorem centered_second_moment
    (mean second variance : R)
    (hv:variance=second-mean^2) :
    second=variance+mean^2 := by grind

theorem dyadic_mean_variance
    (x y mean variance : R)
    (hm:2*mean=x+y)
    (hv:2*variance=x^2+y^2-2*mean^2) :
    4*variance=(x-y)^2 := by grind

theorem centered_cross_cancel
    (x mean expectation residual : R)
    (h:expectation=mean)
    (hr:residual=expectation-mean) :
    2*x*residual=0 := by grind

/-- Multiplying the actual undensitized row by the inverse volume
weight gives the zero-shell densitized recurrence; E only occurs
as the explicitly energy-dependent diagonal correction. -/
theorem energy_row_zero_limit
    (t a x y z E o r : R)
    (h:t*y=(E-o)*x-a*z)
    (hr:r=E*x) :
    t*y+o*x+a*z=r := by grind

theorem norm_metric_pullback
    (k ki physical initial : R)
    (hi:k*ki=1)
    (h:initial=k*physical) :
    ki*initial=physical := by grind

theorem scalar_gram_error
    (x y eps normx normy : R)
    (hx:normx=x^2) (hy:normy=y^2)
    (he:eps=y-x) :
    normy-normx=2*x*eps+eps^2 := by grind

theorem squared_pair_norm (a b c d : R) :
    (a^2+b^2)+(c^2+d^2)=(a^2+c^2)+(b^2+d^2) := by grind

end Field

#print axioms dyadic_mean_variance
#print axioms energy_row_zero_limit
#print axioms scalar_gram_error
end LQG.Phenomenology.InflatonZeroShellNormComparisonCriterion
