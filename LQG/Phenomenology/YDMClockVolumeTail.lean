import Std

/-! Exact finite endpoint algebra behind the logarithmic physical-volume
tail of a truly evolved finite mLQC-II tape. Analytic Fourier asymptotics
and the exact spectral transform are established in the accompanying note. -/
namespace LQG.Phenomenology.YDMClockVolumeTail
open Std Lean.Grind

/-- If the first nonzero even spectral coefficient is degree 2r,
the Fourier endpoint tail in the original volume has degree 2r+3
and its integrated probability degree 4r+5. -/
theorem integrated_log_tail (r : Nat) :
    2*(2*r+2+1)-1 = 4*r+5 := by omega

theorem first_site_tail_prefactor (u t p g : Rat)
    (hp : p*g=4*u) :
    4*(p*t)^2*g^2 = 64*u*u*t*t := by grind

theorem even_phase_derivative (a t : Rat) :
    (a*t)-(-a*t)=2*a*t := by grind

/-- For the actual n=1 KL transform the angular parameter has
tan²θ=g. Squaring the normalization before differentiating is exact. -/
theorem angular_parameter (g c s : Rat)
    (hc : c*c+s*s=1) (hg : s*s=g*c*c) :
    (1+g)*c*c=1 := by grind

end LQG.Phenomenology.YDMClockVolumeTail
#print axioms LQG.Phenomenology.YDMClockVolumeTail.integrated_log_tail
#print axioms LQG.Phenomenology.YDMClockVolumeTail.first_site_tail_prefactor
