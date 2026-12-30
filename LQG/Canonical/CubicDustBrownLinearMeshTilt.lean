import Std

/-! Enlarged genuine ordinary Brown stable tube: smooth physical tilt
O(μ), with the original graph error O(μ²). This checks the exact scaling
of the local Hessian terms; the finite-word analytic proof is in note. -/
namespace LQG.Canonical.CubicDustBrownLinearMeshTilt

/-- A scalar-square Hessian term uses μ c' on BOTH sides,
when the physical vector density is order μ, not μ². -/
theorem scalarSquare (mu a c x y : Rat) (h : c=mu^2*a) :
    c*x*y=a*(mu*x)*(mu*y) := by grind

/-- The mixed scalar/vector term needs only ONE μ factor. -/
theorem scalarVector (mu c a x y : Rat) (h : c=mu*a) :
    c*x*y=a*(mu*x)*y := by grind

/-- A smooth weight near a constant is of order μ² in the local
weight difference even when its total perturbation is order μ. -/
theorem localWeightDifference (mu si sj weighti weightj df : Rat)
    (hi : weighti=1+mu*si) (hj : weightj=1+mu*sj)
    (hd : si-sj=mu*df) : weighti-weightj=mu^2*df := by grind

/-- Consequently the raw μ^-2 Hessian price of the weight difference
is canceled, even without a local scalar Hessian cancellation. -/
theorem localWeightedHessian (mu diff hess d h : Rat)
    (hd : diff=mu^2*d) (hh : mu^2*hess=h) : diff*hess=d*h := by grind

/-- In the O(μ²) error tube a local second derivative change and a
weight change both retain uniform coefficients after the physical
normalization of the original signed words. -/
theorem vectorSecondCorrection (mu w0 dw d0 dd base pert : Rat)
    (hm : mu≠0) (hw : w0=mu*base) (hW : dw=mu^2*pert)
    (hd : d0=1/mu^2) (hD : dd=1) :
    (w0+dw)*(d0+dd)-w0*d0 = mu*base+pert+mu^2*pert := by grind

/-- The larger true tilt parameter and the regulator have distinct
first orders; the symmetric finite response retains the physical
quadratic coefficient even though regulator and squared tilt are
both order μ². -/
def response (mu s a v b u : Rat) := a+mu*s*v+mu^2*(b+s^2*u)

theorem evenResponse (mu s a v b u : Rat) :
    response mu s a v b u+response mu (-s) a v b u-2*response mu 0 a v b u
      =2*mu^2*s^2*u := by
  unfold response
  grind

theorem oddResponse (mu s a v b u : Rat) :
    response mu s a v b u-response mu (-s) a v b u=2*mu*s*v := by
  unfold response
  grind

#print axioms scalarSquare
#print axioms scalarVector
#print axioms localWeightDifference
#print axioms localWeightedHessian
#print axioms vectorSecondCorrection
#print axioms evenResponse
#print axioms oddResponse
end LQG.Canonical.CubicDustBrownLinearMeshTilt
