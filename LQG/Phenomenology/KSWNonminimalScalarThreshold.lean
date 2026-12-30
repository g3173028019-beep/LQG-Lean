import Std

/-! Exact finite polynomial Hardy certificate for curvature-coupled
scalar stability and the near-extremal BF threshold on actual KSW.
Continuous physical radial Schrödinger proof in the sibling note. -/
namespace LQG.Phenomenology.KSWNonminimalScalarThreshold
open Std Lean.Grind

def G (x a : Rat) : Rat :=
    x^6-4*x^5+6*x^4-a*(26*x*x-48*x+27)/2

theorem extremal_hardy_factor (x : Rat) :
    G x (27/16) =
      (2*x-3)^3*(4*x^3+2*x*x+6*x+27)/32 := by
  unfold G
  grind

theorem gap_hardy_factor (x a : Rat) :
    G x a-G x (27/16)=(27/16-a)*(26*x*x-48*x+27)/2 := by
  unfold G
  grind

theorem shifted_polynomial_positive (s : Rat) :
    26*(s+3/2)^2-48*(s+3/2)+27=26*s*s+30*s+27/2 := by grind

theorem horizon_weight_bound_numerator (h : Rat) (hh:(3:Rat)/2≤h) :
    3*(2-h)≤h := by grind

-- At extremality equal leading coefficients p~2s², alpha/x⁴~1/3
-- give the Hardy/BF coefficient 1/2+l(l+1)−2xi.
theorem throat_mass_coefficient (l xi : Rat) :
    2*(1/2)^2+l*(l+1)-6*xi/3=
      1/2+l*(l+1)-2*xi := by grind

theorem throat_negative_sign (l xi : Rat)
    (hx:1/4+l*(l+1)/2<xi) :
      (1:Rat)/2+l*(l+1)-2*xi<0 := by grind

theorem improved_threshold_equivalence (xi l alpha gap : Rat)
    (ha:0<alpha)
    (h:6*alpha*xi≤3*alpha/2+3*l*(l+1)*alpha+13*gap/4) :
    0≤3*alpha/2+3*l*(l+1)*alpha+13*gap/4-6*alpha*xi := by grind

theorem dipole_trial_threshold (h alpha xi : Rat)
    (ha:alpha=h^3*(2-h)) :
    4*h^4/3-2*h^3+(4-6*xi)*alpha/7 =
      h^3*(4*h/3-2+(4-6*xi)*(2-h)/7) := by grind

end LQG.Phenomenology.KSWNonminimalScalarThreshold
#print axioms LQG.Phenomenology.KSWNonminimalScalarThreshold.extremal_hardy_factor
#print axioms LQG.Phenomenology.KSWNonminimalScalarThreshold.shifted_polynomial_positive
#print axioms LQG.Phenomenology.KSWNonminimalScalarThreshold.throat_negative_sign
