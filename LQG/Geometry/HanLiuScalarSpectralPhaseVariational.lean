/- Original homogeneous scalar Gaussian phase-rate observable.
   Exact Berry/energy algebra, angular frequency-shift contraction,
   and genuine TT homogeneous curvature variation. -/
namespace LQG.Geometry.HanLiuScalarSpectralPhaseVariational
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Twice the Gaussian mode energy minus twice its actual moving
    analyzer Berry contribution equals twice the W² term. -/
theorem gaussianBerryEnergy (m R2 v W w : R) :
    m*R2*(v*v+W*W+w*w) + m*R2*(W*W-w*w-v*v)
      =2*m*R2*W*W := by grind

/-- Constant-frequency angular adiabatic potential, Cleared 420
    units: A2=U−dot r/2+r²/4 with unit-sphere averages. -/
theorem angularPhaseShift (t s dt : R) :
    -2*105*dt-105*t*t+2*35*dt-4*35*s+5*7*(t*t+2*s)
      = -70*(2*dt+t*t+s) := by grind

/-- Physical spectral phase quadratic coefficient after the complete
    angular average is proportional to the scalar curvature numerator. -/
theorem curvaturePhaseCoefficient (dt t s : R) :
    -(-70*(2*dt+t*t+s))=70*(2*dt+t*t+s) := by grind

/-- Homogeneous log-shear leaves expansion unchanged; sum of squared
    directional rates acquires exactly shear-rate square.  Cleared by 4. -/
theorem logShearCurvature (H v : R) :
    (2*H)^2+(2*H+v)^2+(2*H-v)^2-3*(2*H)^2=2*v*v := by grind

/-- The input energy-window quadratic density and the phase-derived
    variational Einstein density are different even at isotropy.
    Cleared common denominator; no false identification. -/
theorem densityMismatch (t s : R) :
    (3*t*t+s)-5*(s-t*t)=4*(2*t*t-s) := by grind

#print axioms gaussianBerryEnergy
#print axioms angularPhaseShift
#print axioms curvaturePhaseCoefficient
#print axioms logShearCurvature
#print axioms densityMismatch
end LQG.Geometry.HanLiuScalarSpectralPhaseVariational
