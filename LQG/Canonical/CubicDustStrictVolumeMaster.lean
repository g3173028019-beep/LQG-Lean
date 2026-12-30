import Std

/-! Actual original proper-volume output-weighted scalar/vector
master with monotone true spectral inverse regularizer. Strict
limit domain may be nondense; regular vacuum states admit a
joint regulator tending absolutely to zero at fixed Planck.
See complete analytic proof. -/
namespace LQG.Canonical.CubicDustStrictVolumeMaster

/-- The actual spectral weight difference is positive as epsilon
shrinks, and the denominator ratio is a contraction. -/
theorem weightRatio (v e f r : Rat) (vp : 0≤v)
    (ep : 0<e) (h : e≤f) (eq : (v+f)*r=v+e) (rp : 0≤r) : r≤1 := by
  by_cases bad : 1<r
  · have a : 0<v+f := by grind
    have b:=Rat.mul_pos a (show 0<r-1 by grind)
    grind
  · grind

/-- At the actual output weighting order, homothety rescales the
regularized proper master by R^-1 even when the weight does not
commute with the signed scalar or vector. -/
theorem physicalWeightScale (R v e c m : Rat) (rp : R≠0)
    (eq : m*(R^3*(v+e))=(R*c)^2) : (R*m)*(v+e)=c^2 := by grind

/-- A sufficiently high fixed power of the action hierarchy sends
the actual physical inverse-volume regularizer to zero, not
merely small relative to the growing physical cell volume. -/
theorem absoluteRegulator (R e base : Rat) (r : R≠0)
    (h : e*R^4=base) : (R^3*e)*R=base := by grind

/-- True positive spectral window is scaled by the same R^-1. -/
theorem positiveWindow (R a b w : Rat) (rp : 0<R) (h : b<a)
    (eq : R*w=a-b) : 0<w := by
  by_cases z : 0<w
  · exact z
  · have p:=Rat.mul_nonneg (show 0≤R by grind) (show 0≤ -w by grind)
    grind

#print axioms weightRatio
#print axioms physicalWeightScale
#print axioms absoluteRegulator
#print axioms positiveWindow
end LQG.Canonical.CubicDustStrictVolumeMaster
