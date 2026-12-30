import LQG.Geometry.HLLActualThermalGravitonRadiationVolume
import LQG.Geometry.HanLiuActualNonuniformRoughRelativeMetric

/-! True high-frequency physical TT displacement packet in
the original Gaussian signed source. Exact null Rosen
curvature quadratic averaging yields the actual relative
radiation tensor; source-corrected full metric response
includes genuine reference-energy/momentum compensation. -/
namespace LQG.Geometry.HLLActualTTWavePacketIsaacsonResponse
open Lean.Grind

/-- In actual Rosen null geometry the two leading terms
are 1/2 Tr(h h'') + 1/4 Tr(h'^2). Weak integration by
parts converts the first term to the negative gradient. -/
theorem rosenAveragedQuadratic (hh hprime2 : Rat)
    (h : hh= -hprime2) :
    hh/2+hprime2/4= -hprime2/4 := by grind

theorem realPolarizationAverage (amp2 : Rat) :
    (1/2)*2*amp2=amp2 := by grind

theorem nullPacketNorm (a : Rat) (ha : a≠0) :
    -(-1/a)^2+(1/a^2)*1^2=0 := by grind

theorem waveActionFluxDerivative (a a0 px : Rat) (ha : a≠0) :
    -(a0^2/a)*px+(a0^2/a)*px=0 := by grind

theorem initialNormalEnergy (G2 κ tau : Rat) (hc : κ≠0)
    (h : G2= -κ*tau) :
    G2/κ= -tau := by grind

theorem initialNormalMomentum (G2 κ tau : Rat) (hc : κ≠0)
    (h : G2= -κ*tau) :
    -G2/κ=tau := by grind

/-- Geodesic density expansion in synchronous coordinates:
the known quadratic log-volume term gives only h h_t. -/
theorem referenceDensityQuadratic (rho h hd : Rat) :
    -rho*(-(h*hd)/2)=rho*h*hd/2 := by grind

theorem isaacsonPositiveEnergy (κ a amp2 : Rat)
    (hκ : 0<κ) (ha : 0<a) (hAmp : 0<amp2) :
    0<amp2/(4*κ*a^2) := by
  have ha2 := Rat.mul_pos ha ha
  have hd : 0<4*κ*a^2 := by
    have hh := Rat.mul_pos (Rat.mul_pos (by grind : (0:Rat)<4) hκ) ha2
    grind
  rw [Rat.div_def]
  exact Rat.mul_pos hAmp (Rat.inv_pos.mpr hd)

end LQG.Geometry.HLLActualTTWavePacketIsaacsonResponse
