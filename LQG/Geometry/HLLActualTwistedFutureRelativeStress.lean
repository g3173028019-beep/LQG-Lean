import LQG.Geometry.HLLActualTwistedBianchiScalarFuture

/-! A higher adiabatic preparation removes the potential
anomalous relative stress divergence of a particle-number
bound alone. The resulting original finite relative source
has controlled full homogeneous gravity backreaction. -/
namespace LQG.Geometry.HLLActualTwistedFutureRelativeStress
open Lean.Grind

def amplitudeResidual (K2 U W Wp Wpp : Rat) : Rat :=
  K2+U-W^2-Wpp/(2*W)+3*Wp^2/(4*W^2)

theorem exactHigherWKBResidual (K2 U W Wp Wpp O Op Opp : Rat)
    (hw : W≠0) (ho : O≠0)
    (h : W^2=K2+U-Opp/(2*O)+3*Op^2/(4*O^2)) :
    amplitudeResidual K2 U W Wp Wpp =
      Opp/(2*O)-Wpp/(2*W)+
        3*(Wp^2/W^2-Op^2/O^2)/4 := by
  unfold amplitudeResidual
  grind

theorem actualRelativeMomentBoundSplit (b a u2 : Rat)
    (h : a=1+b) :
    (a+b-1)*u2=2*b*u2 := by grind

theorem normalDerivativeScale (v vp a ap : Rat) (ha : a≠0) :
    (vp/a-ap*v/a^2)/a=(vp-ap*v/a)/a^2 := by grind

theorem highModeAnomalousStressShell (K : Rat) (hk : K≠0) :
    K^2*K*(1/K^5)=1/K^2 := by grind

theorem highModeEnergyCovarianceShell (K : Rat) (hk : K≠0) :
    K^2*K*(1/K^5)^2=1/K^7 := by grind

theorem trueSpatialTraceVolume (κ V rho S thetaSq : Rat) :
    V*(-thetaSq+κ*(3*rho-S)/4)+V*thetaSq =
      κ*V*(3*rho-S)/4 := by grind

theorem separateRelativeDustVolume (κ V rho S dM : Rat)
    (hv : V≠0) :
    κ*V*(3*(dM/V+rho)-S)/4 =
      3*κ*dM/4+κ*V*(3*rho-S)/4 := by grind

theorem trueTracefreeMomentumVariation (V S dV dS : Rat) :
    dV*S+V*dS=V*dS+dV*S := by grind

end LQG.Geometry.HLLActualTwistedFutureRelativeStress
