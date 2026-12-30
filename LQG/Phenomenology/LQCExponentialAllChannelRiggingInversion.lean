import Std.Tactic

/-! Infinite-channel two-sided measurement regularization for the
negative-exponential coupled constraint.  These are the squared
energy estimates used on Hilbert vectors or spectral fibers.  No
test family is assumed to contain the unknown volume profile. -/
namespace LQG.Phenomenology.ExponentialAllChannelRiggingInversion
open Lean.Grind

/-- The analytic mismatch J(E) changes the norm of Wx by O(E).
This identity bounds the measured squared norm from below with a
quadratic (not linear) remainder, crucial for uniform inversion. -/
theorem lower_square (x h : Rat) :
    x^2 ≤ 2*(x+h)^2+2*h^2 := by
  have p := OrderedRing.sq_nonneg (a:=x+2*h)
  grind

/-- A Hilbert-space version after Cauchy-Schwarz bounds the cross
term by a pair of real nonnegative norms. -/
theorem lower_norm (x b h : Rat) (hx : 0≤x) (hb : 0≤b)
    (hh : 0≤h) (tri : x≤b+h) : x^2≤2*b^2+2*h^2 := by
  have mul := Rat.mul_nonneg (show 0≤b+h-x by grind)
    (show 0≤b+h+x by grind)
  have p := OrderedRing.sq_nonneg (a:=b-h)
  grind

/-- Squared norm of the rectangular Tikhonov pseudo-inverse:
the bound 1/(2r) holds even at the large or small singular values. -/
theorem damped_inverse (sing r : Rat) :
    4*r^2*sing^2≤(sing^2+r^2)^2 := by
  have p := OrderedRing.sq_nonneg (a:=sing^2-r^2)
  grind

/-- The amount added to the true signed Gram absorbs the negative
O(r^(7/2)) analytic-remainder estimate. Parameterization t=√r;
the data floor is r^(3/2) and the regularizer r². -/
theorem signed_floor (t eps g w : Rat) (approx : t^3*w≤g+eps)
    (small : 2*eps≤t^4) :
    2*t^3*w+t^4≤2*(g+t^4) := by grind

/-- Scalar bias factor at fixed channel weight z and damping h:
contraction plus an explicit regular-source estimate. -/
theorem source_condition (z h f : Rat) (hz : 0≤z)
    (hh : 0≤h) (hf : 0≤f) (eqn : (z+h)*f=h) :
    z*f≤h := by
  have p := Rat.mul_nonneg hh hf
  grind

/-- This is the completed-square variational identity for measured
least squares with a strictly positive diagonal term.  The same
normal equation holds in every finite compression. -/
theorem normal_equation {R : Type} [CommRing R]
    (g reg data x step : R) (eqn : (g+reg)*x=data) :
    (g+reg)*(x+step)^2-2*data*(x+step)
      - ((g+reg)*x^2-2*data*x) = (g+reg)*step^2 := by
  calc
    _=(g+reg)*step^2+2*step*((g+reg)*x-data) := by grind
    _=_ := by rw [eqn]; grind

end LQG.Phenomenology.ExponentialAllChannelRiggingInversion
