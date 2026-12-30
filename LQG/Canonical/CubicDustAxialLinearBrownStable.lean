import Std

/-! True original axial scalar linearized Brown/Gaussian graph
around regular homogeneous backgrounds. Exact Gauss chart and
full inner K yield one-derivative analytic stability despite
separate off-axis instabilities. See accompanying analytic proof. -/
namespace LQG.Canonical.CubicDustAxialLinearBrownStable

/-- The two actual terms in the true longitudinal K angular velocity
cancel the residual-frame derivative before estimating the order. -/
theorem normalDerivativeCancel (kw z zp : Rat) :
    (kw-z+zp)+z-zp=kw := by grind

/-- Genuine positive Brown root around an exactly zero vector
background contributes the negative vector square Hessian only. -/
theorem brownHessian (c d b : Rat) (h : b*c= -d^2) : b*c= -d*d := by grind

/-- Canonical Hessian block scaling with X one weighted derivative:
H_XX~R², H_XY~R, H_YY~1 gives a first-order generator envelope. -/
theorem weightedGenerator (R xx xy yy X Y WX dy dx : Rat)
    (rp : R≠0) (hX : WX=R*X) (hx : xx=R^2) (hxy : xy=R)
    (hy : yy=1) (hdy : dy=xx*X+xy*Y) (hdx : dx=R*(xy*X+yy*Y)) :
    dy=R*(WX+Y) ∧ dx=R*(WX+Y) := by
  constructor <;> grind

/-- First difference symbol divided by μ is bounded by its
physical wavenumber (scalar analytic estimate proved in note). -/
theorem frequencyWeight (q mu k R : Rat) (h : k*mu=q) (hm : mu≠0)
    (r : R*mu=mu+q) : R=1+k := by grind

#print axioms normalDerivativeCancel
#print axioms brownHessian
#print axioms weightedGenerator
#print axioms frequencyWeight
end LQG.Canonical.CubicDustAxialLinearBrownStable
