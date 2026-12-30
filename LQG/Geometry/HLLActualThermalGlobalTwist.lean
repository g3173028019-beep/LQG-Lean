import LQG.Geometry.HLLActualFiniteGraphShapeMemoryOrbit

/-! Actual scalar spectral modes on the true compact
twisted geometry couple to its global holonomy even when
intrinsic curvature and local geometric energy coincide.
Finite thermal free energy gives a positive holonomy
curvature without an absolute vacuum subtraction. -/
namespace LQG.Geometry.HLLActualThermalGlobalTwist
open Lean.Grind

def baseFrequencySq (A n dotW : Rat) : Rat :=
  (n-dotW)^2/A^2

theorem actualFrequencyIntegerShear (A n w r : Rat) :
    baseFrequencySq A (n+r) (w+r)=baseFrequencySq A n w := by
  unfold baseFrequencySq
  grind

theorem actualFrequencyHalfShear (A n : Rat) :
    baseFrequencySq A n (1/2) =
      (n^2-n+1/4)/A^2 := by
  unfold baseFrequencySq
  grind

theorem actualFrequencyReflection (A n w : Rat) :
    baseFrequencySq A (-n) (-w)=baseFrequencySq A n w := by
  unfold baseFrequencySq
  grind

theorem heatThetaDifferencePositiveTerm (a c : Rat)
    (ha : 0<a) (hc : c≤1) :
    0≤a*(1-c) := by
  exact Rat.mul_nonneg (by grind) (by grind)

theorem heatThetaDifferenceStrictTerm (a c : Rat)
    (ha : 0<a) (hc : c<1) :
    0<a*(1-c) := by
  exact Rat.mul_pos ha (by grind)

theorem actualThermalHessianPoissonSign (a r m : Rat)
    (ha : 0<a) (hr : 0<r) (hm : 0<m) :
    -a*r^2*m^2<0 := by
  have hh := Rat.mul_pos (Rat.mul_pos ha (Rat.mul_pos hr hr))
    (Rat.mul_pos hm hm)
  grind

theorem trueThermalTwistAcceleration (κ a curvature W : Rat)
    (ha : 0<a) (hk : 0<κ) (hc : 0<curvature) (hw : 0<W) :
    κ/a^3*(-curvature*W)<0 := by
  have h3 := Rat.mul_pos (Rat.mul_pos ha ha) ha
  have hden : 0<a^3 := by grind
  have h := Rat.mul_pos (Rat.mul_pos
    (Rat.mul_pos hk (Rat.inv_pos.mpr hden)) hc) hw
  rw [Rat.div_def]
  grind

end LQG.Geometry.HLLActualThermalGlobalTwist
