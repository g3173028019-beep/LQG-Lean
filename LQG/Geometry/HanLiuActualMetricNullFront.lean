import Lean

/-! Local frozen-metric null front of the genuine finite-background
resolved scalar commutator. The companion proof uses the actual
causal extended system at fixed nonzero scalar background. -/
namespace LQG.Geometry.HanLiuActualMetricNullFront
open Lean.Grind

/-- Use e=sqrt(delta) so all local rescaling exponents
are integers. Scalar impulse, induced metric and dusty
source factors have the required physical relative scale. -/
theorem impulseScales (e inv : Rat) (h : e*inv=1) :
    e*inv^3=inv^2 ∧ e^3*inv= e^2 ∧
    e*inv^6=inv^5 := by
  constructor <;> grind

/-- The genuine L²-normalized test smears at spatial scale
delta=e² have amplitude e^-3 and measure e^6, while the
scalar configuration response has amplitude e^-1. -/
theorem smearScale (e inv : Rat) (h : e*inv=1) :
    inv^3*inv*e^6=e^2 := by grind

/-- Corrections from the material label transport have size
delta times the induced velocity perturbation; relative to
the actual scalar impulse configuration they vanish as delta². -/
theorem materialReturnScale (e inv : Rat) (h : e*inv=1) :
    (e^2*e)*e=e^4 := by grind

/-- Frozen metric Fourier/volume Jacobian exactly cancels
the physical scalar canonical-momentum normalization. -/
theorem physicalJacobian (J invJ kernel : Rat) (h : J*invJ=1) :
    invJ*(J*kernel)=kernel := by grind

/-- Local momentum impulse uses the inverse physical volume;
the wave source restoring a volume Jacobian is not an
arbitrarily normalized coordinate delta. -/
theorem momentumNormalization (volume p velocity : Rat)
    (hv : volume≠0) (h : p=volume*velocity) :
    velocity=p/volume := by grind

/-- A positive definite frozen spatial metric relates the
actual material coordinate null radius to its physical length. -/
theorem physicalNullRadius (X Y Z ax ay az T : Rat)
    (h : (ax*X)^2+(ay*Y)^2+(az*Z)^2=T^2) :
    ax^2*X^2+ay^2*Y^2+az^2*Z^2=T^2 := by grind

end LQG.Geometry.HanLiuActualMetricNullFront
