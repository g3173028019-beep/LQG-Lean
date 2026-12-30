import Std

/-! Exact finite algebra for the singular small-mass rescaling of the
actual minimal EMG radial equation and its Bessel limit. -/
namespace LQG.Phenomenology.EMGHawkingSmallMassBessel
open Std Lean.Grind

theorem scale_g_squared (eps f y G : Rat)
    (hG : G*G*y*y=f*f*(eps*y*y+f)) :
    y*y*(G*G)-eps*f*f*y*y=f^3 := by grind

theorem bessel_chain_equation (z y J Jp Jpp Fy Fyy : Rat)
    (h1 : Fy=z*y*Jp)
    (h2 : Fyy=z*Jp+z*z*y*y*Jpp) :
    Fy+y*Fyy+z*z*y*y*y*J =
      2*z*y*(Jp+(z*y*y/2)*(Jpp+J)) := by grind

theorem bessel_regular_reduction (z y J Jp Jpp Fy Fyy : Rat)
    (h1 : Fy=z*y*Jp)
    (h2 : Fyy=z*Jp+z*z*y*y*Jpp)
    (hB : Jp+(z*y*y/2)*(Jpp+J)=0) :
    Fy+y*Fyy+z*z*y*y*y*J=0 := by
  have h := bessel_chain_equation z y J Jp Jpp Fy Fyy h1 h2
  grind

theorem scaled_plane_amplitude (c s amp : Rat) (h : c*c+s*s=1) :
    (amp*c)^2+(amp*s)^2=amp*amp := by grind

theorem original_flux_normalization (a b : Rat)
    (h : a*a-b*b=1) : a*a=1+b*b := by grind

end LQG.Phenomenology.EMGHawkingSmallMassBessel
#print axioms LQG.Phenomenology.EMGHawkingSmallMassBessel.bessel_regular_reduction
