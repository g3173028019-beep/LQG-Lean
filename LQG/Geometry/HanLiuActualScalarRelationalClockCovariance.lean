import LQG.Geometry.HanLiuActualMomentumResolvedMatterGeometryEntropy

/-! In the SAME original signed dust+scalar model, an actual
scalar-clock-conditioned geometry readout has a real
material time subtraction in its leading Gaussian
fluctuation. No new scalar-root Hamiltonian is introduced. -/
namespace LQG.Geometry.HanLiuActualScalarRelationalClockCovariance
open Lean.Grind

theorem trueClockSubstitution (v w C G u z : Rat)
    (hv : v≠0) (hz : z=v*u+C) :
    G+w*u=G-(w/v)*C+(w/v)*z := by grind

theorem localPriorCancellation (prior jac num den : Rat)
    (hp : prior≠0) (hj : jac≠0) (hd : den≠0) :
    ((prior/jac)*num)/((prior/jac)*den)=num/den := by grind

theorem relationalVarianceExpansion
    (vg vc cov r : Rat) :
    vg+(-r)^2*vc+2*(-r)*cov=vg+r^2*vc-2*r*cov := by grind

theorem covarianceSchurForm (vg vc cov r : Rat)
    (hc : vc≠0) :
    vg+r^2*vc-2*r*cov =
      (vg-cov^2/vc)+vc*(r-cov/vc)^2 := by grind

theorem pureInitialClockNoise (vg vc r : Rat)
    (hvc : 0<vc) (hr : r≠0) :
    vg<vg+r^2*vc := by
  have hh : 0<r^2 := by
    by_cases hp : 0<r
    · have hh := Rat.mul_pos hp hp
      grind
    · have hn : 0< -r := by grind
      have hh := Rat.mul_pos hn hn
      grind
  have hp := Rat.mul_pos hh hvc
  grind

theorem preserveClockVarianceGap (vg vc r c : Rat)
    (h : 2*r*c < r^2*vc) :
    vg<vg+r^2*vc-2*r*c := by grind

/-- A finite instrument clock window supplies an independent
classical variance, separate from the true quantum
geometry-clock covariance. -/
theorem windowVariance (vg vc cov r vz : Rat) :
    vg+r^2*(vc+vz)-2*r*cov=
      (vg+r^2*vc-2*r*cov)+r^2*vz := by grind

theorem intervalTailScale (h error : Rat) (hh : h≠0) :
    h^2*error/h=h*error := by grind

end LQG.Geometry.HanLiuActualScalarRelationalClockCovariance
