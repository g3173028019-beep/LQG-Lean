/- Matter + gravity signed Gaussian dust scale identity, massless
   dust mode energy and finite scalar-state geometric Ward response.
   Coefficients are rationally cleared; physical transfer in the note. -/
namespace LQG.Geometry.HanLiuScalarDustEnergyVolumeWard
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Four Hamiltonian weights, keeping the *total* signed dust energy. -/
theorem coupledScaleIdentity (T U K W : R) :
 -3*(T+K)+(U+W) = -3*(T+K+U+W)+4*(U+W) := by grind

/-- Scalar mode F'=q(-x+i(x²-1)) times the common phase/amplitude.
    In a∝η², physical derivative is F'-2F/η, so kinetic includes x⁴. -/
theorem scalarKineticPolynomial (x : R) :
  (-3*x)*(-3*x)+(3*x*x-1)*(3*x*x-1) =
    1+3*x*x+9*x*x*x*x := by grind

theorem scalarEnergyPolynomial (x : R) :
 (1+3*x*x+9*x*x*x*x)+(1+x*x) = 2+4*x*x+9*x*x*x*x := by grind

/-- Proper-mode energy drift, with a'/a=2/η and x'=-x/η. -/
theorem scalarRedshiftPolynomial (x : R) :
 -(2+4*x*x+9*x*x*x*x)-(4*x*x+18*x*x*x*x) =
  -3*(1+3*x*x+9*x*x*x*x)+(1+x*x) := by grind

/-- Clear denominator 3 in the positive pressure excess over radiation. -/
theorem pressureAboveRadiation (x : R) :
  (3*(1+3*x*x+9*x*x*x*x)-(1+x*x))-(2+4*x*x+9*x*x*x*x)
   = 4*x*x+18*x*x*x*x := by grind

theorem pressureBelowStiff (x : R) :
  3*(2+4*x*x+9*x*x*x*x)-(3*(1+3*x*x+9*x*x*x*x)-(1+x*x))
   = 4*(1+x*x) := by grind

/-- Pressure and gradient response entering independent physical meters. -/
theorem energyGeometryWard (K W : R) :
 (-3*K+W)+3*(K+W) = 4*W := by grind

#print axioms coupledScaleIdentity
#print axioms scalarKineticPolynomial
#print axioms scalarEnergyPolynomial
#print axioms scalarRedshiftPolynomial
#print axioms pressureAboveRadiation
#print axioms pressureBelowStiff
#print axioms energyGeometryWard
end LQG.Geometry.HanLiuScalarDustEnergyVolumeWard
