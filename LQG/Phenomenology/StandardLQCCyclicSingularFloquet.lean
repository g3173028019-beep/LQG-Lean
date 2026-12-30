import Std

/-! Exact finite algebra for the quantitative singular small-negative-Λ
Floquet asymptotics of the physical scalar on the standard cyclic background.
The continuous Volterra limit is proved analytically in the paired note. -/
namespace LQG.Phenomenology.StandardLQCCyclicSingularFloquet
open Std Lean.Grind

-- f=r+(1-r)sin²(θ/2); on x=tan(θ/2) this is
-- (r+x²)/(1+x²), after clearing the denominator.
theorem tangent_chart_density (r x : Rat) :
    r*(1+x*x)+(1-r)*x*x=r+x*x := by grind

theorem tangent_chart_monotonic (r x y : Rat) :
    (r+y*y)*(1+x*x)-(r+x*x)*(1+y*y)=
      (1-r)*(y*y-x*x) := by grind

-- Canonical momentum scale changes conjugate the matrix; trace and
-- determinant are independent of this constant positive scale.
theorem momentum_rescale_det (a b c d r ri : Rat) (h:r*ri=1) :
    a*d-(b*ri)*(c*r)=a*d-b*c := by grind

theorem half_trace_limit_split (a c l rem : Rat) :
    4*a*(l*c+rem)-2=l*(4*a*c)+(4*a*rem-2) := by grind

theorem normalized_trace (a c d l li : Rat)
    (h:l*li=1) (hd:d=l*c) :
    li*(4*a*d-2)=4*a*c-2*li := by grind

-- For determinant-one monodromy, the large multiplier differs
-- from the trace by the reciprocal multiplier.
theorem reciprocal_root_difference (T g d : Rat)
    (h:g+d=T) : T-g=d := by grind

theorem multiplier_absolute_trace_bracket (T g d : Rat)
    (h:g+d=T) (hg:0<g) (hd:0<d) (hs:d<1) :
    g<T ∧ T<g+1 := by grind

theorem singular_prufer_phase (q z nu w : Rat) :
    z*(nu*z)-q*(-nu*q-2*w*z)=nu*(q*q+z*z)+2*w*q*z := by grind

end LQG.Phenomenology.StandardLQCCyclicSingularFloquet
#print axioms LQG.Phenomenology.StandardLQCCyclicSingularFloquet.tangent_chart_density
#print axioms LQG.Phenomenology.StandardLQCCyclicSingularFloquet.half_trace_limit_split
#print axioms LQG.Phenomenology.StandardLQCCyclicSingularFloquet.multiplier_absolute_trace_bracket
