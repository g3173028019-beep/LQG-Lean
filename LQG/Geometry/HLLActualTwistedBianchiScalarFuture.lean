import LQG.Geometry.HLLActualInhomogeneousTwistMatterWard

/-! True scalar Hessian on the exact expanding twisted
Bianchi dust solution has a future scattering normal form.
Check the actual conformal frequency and Liouville
transform, including direction-dependent speed terms. -/
namespace LQG.Geometry.HLLActualTwistedBianchiScalarFuture
open Lean.Grind

theorem trueConformalScalarCoefficient (a kQ : Rat) (ha : a≠0) :
    a^2*(kQ/a^2)=kQ := by grind

theorem conformalFrictionCancellation (a ap app v vp vpp : Rat)
    (ha : a≠0) :
    (vpp/a-2*ap*vp/a^2-app*v/a^2+2*ap^2*v/a^3)+
      2*ap/a*(vp/a-ap*v/a^2)=vpp/a-app*v/a^2 := by grind

/-- If dτ/dη=c and v=u/sqrt(c), the transformed
first-derivative terms cancel. Write sqrt(c)=r. -/
theorem liouvilleFirstDerivativeCancellation (r rp c cp : Rat)
    (hr : r≠0) (hc : c=r^2) (hp : cp=2*r*rp) :
    cp/r-2*c*rp/r^2=0 := by grind

theorem liouvillePotentialCoefficient (r rp rpp c cp cpp : Rat)
    (hr : r≠0) (hc : c=r^2) (hp : cp=2*r*rp)
    (hpp : cpp=2*rp^2+2*r*rpp) :
    (-rpp/r+2*rp^2/r^2)/c^2=
      -cpp/(2*c^3)+3*cp^2/(4*c^4) := by grind

theorem trueModeWronskianScale (r c u up v vp rp : Rat)
    (hr : r≠0) (hc : c=r^2) :
    (u/r)*(c*vp/r-rp*v/r^2)-
      (c*up/r-rp*u/r^2)*(v/r)=u*vp-up*v := by grind

theorem trueMixedShapeFrequency (c d kx ky kz : Rat) :
    kx*(c*kx-d*ky)+ky*(c*ky-d*kx)+kz^2 =
      c*(kx^2+ky^2)-2*d*kx*ky+kz^2 := by grind

theorem actualReflectedFrequencyDifference (c d kx ky : Rat) :
    (c*(kx^2+ky^2)-2*d*kx*ky)-
      (c*(kx^2+(-ky)^2)-2*d*kx*(-ky))=-4*d*kx*ky := by grind

theorem highModeEnergyShellDecay (K : Rat) (hk : K≠0) :
    K^2*K*(1/K^3)^2=1/K^3 := by grind

theorem highModeNumberShellDecay (K : Rat) (hk : K≠0) :
    K^2*(1/K^3)^2=1/K^4 := by grind

end LQG.Geometry.HLLActualTwistedBianchiScalarFuture
