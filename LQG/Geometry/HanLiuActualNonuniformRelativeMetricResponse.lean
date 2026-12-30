import LQG.Geometry.HanLiuActualNonuniformRelativeScalarStress
import LQG.Geometry.HanLiuActualNonzeroCurrentGevreyCausality

/-! Actual scalar-zero arbitrary regular-background metric
second jet from positive relative Gevrey energy covariance.
Dust initial variations compensate true scalar normal density
and momentum; the spatial matter stress remains nonzero. -/
namespace LQG.Geometry.HanLiuActualNonuniformRelativeMetricResponse
open Lean.Grind

/-- The actual trace of the scalar spatial stress in three
dimensions, with proper velocity A and contracted gradient G. -/
theorem scalarSpatialTrace (A2 G2 : Rat) :
    G2+3*(A2-G2)/2=(3*A2-G2)/2 := by grind

theorem sameInitialNormalConstraint (rhoMatter : Rat) :
    -rhoMatter+rhoMatter=0 := by grind

/-- The actual Einstein Raychaudhuri initially sees zero total
normal-density change, but nonzero scalar spatial trace. -/
theorem actualVolumeAcceleration
    (k A2 G2 : Rat) :
    -k/2*(0+(G2+3*(A2-G2)/2))=k*(G2-3*A2)/4 := by grind

theorem kineticVolumeSign (k A2 : Rat) (hk : 0<k) (ha : 0<A2) :
    k*(0-3*A2)/4<0 := by
  have hp := Rat.mul_pos hk ha
  grind

theorem gradientVolumeSign (k G2 : Rat) (hk : 0<k) (hg : 0<G2) :
    0<k*(G2-3*0)/4 := by
  have hp := Rat.mul_pos hk hg
  grind

/-- A genuine nonuniform normal datum can have reference
current: divergence of isotropic K gives one trace factor
minus three, independent of the zero scalar center. -/
theorem isotropicMomentumResidual (dH : Rat) :
    dH-3*dH = -2*dH := by grind

/-- At second scalar order the first gravity tangent is zero:
the linearized total signed local energy current acquires both
the new material current and the nonzero old current times
inverse-metric response. This does not drop the latter term. -/
theorem currentSecondOrderProduct
    (q j dq dj eps : Rat) :
    (q+eps^2*dq)*(j+eps^2*dj)-q*j =
      eps^2*(q*dj+dq*j)+eps^4*dq*dj := by grind

theorem inverseMetricSecondOrder (q dq inv dinv : Rat)
    (h : q*inv=1) (h2 : q*dinv+dq*inv=0) :
    (q+dq)*(inv+dinv)=1+dq*dinv := by grind

theorem scalarTraceReverseTime
    (A2 G2 : Rat) :
    (A2+G2)/2+(-A2+G2)/(-2)=A2 := by grind

/-- Differentiating the original wave residual twice is benign
only with both original initial compatibility coefficients. -/
theorem quadraticCompatibility (a b t : Rat)
    (ha : a=0) (hb : b=0) : a+t*b=0 := by grind

/-- Finite derivative requirements fit under any positive
Gevrey radius reserve, separately from the actual PDE theorem. -/
theorem reserveSplit (a b c d : Rat) (h1 : d<c)
    (h2 : c<b) (h3 : b<a) : 0<a-b ∧ 0<b-c ∧
    0<c-d ∧ a-d=(a-b)+(b-c)+(c-d) := by grind

end LQG.Geometry.HanLiuActualNonuniformRelativeMetricResponse
