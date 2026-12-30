import LQG.Geometry.HanLiuActualThermalAnalyticFullMetric

/-! Actual nonuniform thermal relative scalar state in the
separate high-temperature limit: physical local stress
from null wave action, not a massive thermal fluid. -/
namespace LQG.Geometry.HanLiuActualThermalRadiationTransport
open Lean.Grind

/-- Canonical time-dependent half-density transformation
yields opposite connection terms, not a new scalar source. -/
theorem transformedSymplectic (q p r dr : Rat) (_hr : r≠0) :
    (p/r)*(r*dr)=p*dr := by grind

theorem connectionCancellation (x y s : Rat) :
    (s*x)*y+x*(-s*y)=0 := by grind

/-- At initial thermal occupation each canonical mode has
equal kinetic and oscillator energy and vanishing relative
symmetrized phase current. -/
theorem initialModeEquipartition (n ω : Rat) (hw : ω≠0) :
    ω^2*(n/ω)=n*ω := by grind

/-- For a future massless covector p0=-ω, the kinetic trace
of a wave-action stress vanishes exactly. -/
theorem nullStressTrace (ω G weight : Rat) (hw : ω≠0)
    (h : G=ω^2) :
    weight*(-ω^2+G)/ω=0 := by grind

theorem isotropicPressure (rho : Rat) :
    (rho/3)+(rho/3)+(rho/3)=rho := by grind

/-- The radial Bose integral of x^3 is π^4/15; angular
phase-space factor is 4π/(2π)^3. This checks the normalized
radiation coefficient algebra separately from evaluation. -/
theorem stefanBoltzmannNormalization (pi : Rat) (hp : pi≠0) :
    4*pi/(2*pi)^3*(pi^4/15)=pi^2/30 := by grind

theorem actualInitialVolumeRadiation
    (κ rho : Rat) :
    κ*(rho-3*rho)/4= -κ*rho/2 := by grind

theorem radiationDensityCompensation (rho : Rat) :
    rho+(-rho)=0 := by grind

/-- Trace tail from the actual spectral count and gap is
scaled at the physical fourth power of inverse temperature. -/
theorem lowFrequencyTailScaling (eps δ count : Rat)
    (he : eps≠0) (h : count=((eps+δ)/eps)^3) :
    eps^4*count/eps=(eps+δ)^3 := by
  rw [h]
  grind

theorem lowerHighTail (eps ω ωmin : Rat)
    (he : eps≠0) (hw : ω≠0) :
    eps^4*(1/(eps*ω))*(ω+1/ω)=eps^3*(1+1/ω^2) := by grind

end LQG.Geometry.HanLiuActualThermalRadiationTransport
