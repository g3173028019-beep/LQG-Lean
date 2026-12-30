/- Actual scalar proper spectral-window Bianchi stress.
   Finite angular moment contractions, conservation and local-action
   comparison; adiabatic actual oscillator expansion in note. -/
namespace LQG.Geometry.HanLiuMovingSpectralBianchiStress
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Angular weights multiplied by 105 for h=Σ H_i n_i².
    Quadratic energy numerator is 6θ²+2ΣH_i² over 15. -/
theorem angularEnergy (t s : R) :
    105*t*t-2*35*t*t+7*(t*t+2*s)=7*(6*t*t+2*s) := by grind

/-- Exact cleared directional pressure coefficient.  A0,Ai are the
    angular averages of the second adiabatic frequency shift times 420;
    B0,Bi are the squared (θ-h) angular averages times 105.
    Sum A/4 + B/16 - weighted B/8 uses denominator 1680. -/
theorem angularPressure (t s h dt dh : R) :
    ((-2*105*dt-105*t*t+2*35*dt-4*35*s+5*7*(t*t+2*s))
       -(-2*35*dt-35*t*t+2*7*(dt+2*dh)-4*7*(s+2*h*h)
           +5*(t*t+2*s+4*t*h+8*h*h)))
       +(105*t*t-2*35*t*t+7*(t*t+2*s))
       -2*(35*t*t-14*t*(t+2*h)+(t*t+2*s+4*t*h+8*h*h))
      =14*(2*t*h-2*dh-6*dt-3*s-3*t*t) := by grind

/-- The actual moving-window quadratic density coefficient compared
    with the Einstein tensor coefficient calibrated on isotropic FLRW. -/
theorem shearDensityResidual (t s : R) :
    (3*t*t+s)-5*(t*t-s)=2*(3*s-t*t) := by grind

/-- Positive directional variance in the previous residual. -/
theorem shearVariance (x y z : R) :
    3*(x*x+y*y+z*z)-(x+y+z)^2
      =(x-y)^2+(y-z)^2+(z-x)^2 := by grind

/-- Pressure residual even after matching the quadratic density with
    a normalized-clock local expansion/shear-squared functional. -/
theorem foliationPressureResidual (t s h dt dh : R) :
    (2*t*h-2*dh-6*dt-3*s-3*t*t)
      -(s-3*t*t-6*dt-2*dh-2*t*h)=4*(t*h-s) := by grind

/-- The residual directional stresses do zero net instantaneous work. -/
theorem residualNoWork (x y z : R) :
    x*((x+y+z)*x-(x*x+y*y+z*z))+
    y*((x+y+z)*y-(x*x+y*y+z*z))+
    z*((x+y+z)*z-(x*x+y*y+z*z))=0 := by grind

#print axioms angularEnergy
#print axioms angularPressure
#print axioms shearDensityResidual
#print axioms shearVariance
#print axioms foliationPressureResidual
#print axioms residualNoWork
end LQG.Geometry.HanLiuMovingSpectralBianchiStress
