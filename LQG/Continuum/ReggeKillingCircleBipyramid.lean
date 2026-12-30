import Init.Grind
/-! Algebra at the curved-clock cell and Schlaefli/Killing reduction,
not a formal proof of the real-angle or uniform interval estimates. -/
namespace LQG.Continuum.ReggeKillingCircleBipyramid
/-- In signed base units the horizontal shell cancels its linear
volume contribution on each simplex, on contracting the normal closure. -/
theorem affine_shell (a b c d x : Rat) (hc : a+b+c+d=0) :
 a*x+b*x+c*x+d*x=0 := by grind
/-- Remove the apparent small-circle division in the exact Euler row. -/
theorem safe_row (n u r t B A atc rhs eps : Rat)
 (h : 2*n*u=eps) (r1 : A=B*r) (j : rhs*r=12*n*A*u*t*atc) (hr : r≠0) :
 rhs=6*eps*B*t*atc := by grind
/-- For l=4,r=1 the linear clock work and leading cubic finite-circle
correction have the same angular factor, regardless of the regulator. -/
theorem central_clock_slope (t q : Rat) (ht : t≠0) (eq : 6*t*q=15*t) :
 2*q=5 := by grind
theorem circle_cubic (t q : Rat) (ht : t≠0) (h : t^2=3)
 (eq : 6*t*q + 3*t+5*t^3/4=0) : 8*q = -9 := by grind
#print axioms circle_cubic
end LQG.Continuum.ReggeKillingCircleBipyramid
