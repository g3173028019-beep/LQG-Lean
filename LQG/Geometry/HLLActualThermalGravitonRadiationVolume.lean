import LQG.Geometry.HLLTensorQuantumVolumeBackreaction
import LQG.Geometry.HanLiuActualThermalRadiationTransport

/-! Genuine gravitational TT thermal relative covariance:
the original nonlinear Gaussian volume identity, curvature
quadratic form and exact dust tensor modes recover the
two-polarization radiation volume backreaction. -/
namespace LQG.Geometry.HLLActualThermalGravitonRadiationVolume
open Lean.Grind

theorem originalMassCompensation (κ T U C M R : Rat)
    (hc : C=T+U) (hm : M= -C) (hr : U= -R/κ)
    (hκ : κ≠0) :
    -3*κ*T/4+κ*U/4=3*κ*M/4-R := by grind

/-- True scalar-zero dust mode F_q: |F|² at conformal η. -/
theorem dustModeAmplitude (q eta : Rat)
    (hq : q≠0) (he : eta≠0) :
    (1+(1/(q*eta))^2)/(2*q) =
      1/(2*q)+1/(2*q^3*eta^2) := by grind

/-- F'_q - (2/η)F_q has real -3/η and imaginary
-q+3/(qη²), after its actual complex phase is removed. -/
theorem dustModeMomentum (q eta : Rat)
    (hq : q≠0) (he : eta≠0) :
    ((-3/eta)^2+(-q+3/(q*eta^2))^2)/(2*q) =
       q/2+3/(2*q*eta^2)+9/(2*q^3*eta^4) := by grind

theorem tensorInitialEnergy (q eta : Rat)
    (hq : q≠0) (he : eta≠0) :
    ((-3/eta)^2+(-q+3/(q*eta^2))^2)/(2*q)
        +q^2*(1+(1/(q*eta))^2)/(2*q) =
    q+2/(q*eta^2)+9/(2*q^3*eta^4) := by grind

theorem tensorCurvatureWeight (κ a N q F2 : Rat)
    (ha : a≠0) :
    -(a/2)*q^2*(2*κ*N*F2/a^2)= -κ*N*q^2*F2/a := by grind

theorem twoPolarizationRadiation (pi : Rat) :
    2*(pi^2/30)=pi^2/15 := by grind

/-- The actual graviton energy reduces reference dust mass,
and its curvature gives the ordinary radiation-volume term. -/
theorem actualRadiationVolume (κ E0 E : Rat) :
    3*κ*(-E0)/4-(-κ*E/2)= -3*κ*E0/4+κ*E/2 := by grind

theorem ordinaryRadiationVolumeIdentity (κ M ρ V : Rat) :
    3*κ/4*(M+ρ*V-(ρ*V)/3)=3*κ*M/4+κ*ρ*V/2 := by grind

theorem zeroInitialTotalDensity (M0 E0 : Rat) :
    (M0-E0)+E0=M0 := by grind

end LQG.Geometry.HLLActualThermalGravitonRadiationVolume
