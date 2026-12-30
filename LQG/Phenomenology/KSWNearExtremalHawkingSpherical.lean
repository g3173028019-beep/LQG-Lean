import Std

/-! Finite exact algebra for the actual KSW near-extremal temperature
and massless s-wave greybody normalization.
Analytic uniform scattering and thermal asymptotics in paired note. -/
namespace LQG.Phenomenology.KSWNearExtremalHawkingSpherical
open Std Lean.Grind

theorem horizon_splitting (d : Rat) :
    (27:Rat)/16-(3/2+d)^3*(2-(3/2+d)) =
      9*d*d/2+4*d^3+d^4 := by grind

theorem physical_temperature_slope (H d Ainv : Rat)
    (hh:H=3/2+d) (ha:Ainv=2-H) :
    2*H-2-2*Ainv=4*d := by grind

-- Zero-energy actual s-wave f_- = x/x_H, f_+ = x I,
-- I_s=-1/x². Cross-multiplied exact Wronskian normalization.
theorem zero_energy_wronskian
    (x xp I Ip xH xinv : Rat)
    (hi:x*xinv=1) (hI:Ip= -(xinv*xinv)) :
    x*(xp*I+x*Ip)-xp*(x*I)= -1 := by grind

theorem transmission_normalization (k H : Rat) :
    (2*k*H)^2=4*k*k*H*H := by grind

-- At fixed polymer length, sqrt mass excess controls delta.
theorem extremal_gap_coefficient : (4:Rat)*(27/16)/9=3/4 := by decide +kernel

-- κ²~16/(27 M*³)*(M−M*); κ⁴ coefficient256/729.
theorem near_extremal_kappa_fourth :
    ((16:Rat)/27)^2=256/729 := by decide +kernel

-- L_s~r_e² κ⁴/(120π), r_e²=(9/4)M*².
theorem spherical_luminosity_coefficient :
    (9:Rat)/4*(256/729)/120=8/1215 := by decide +kernel

end LQG.Phenomenology.KSWNearExtremalHawkingSpherical
#print axioms LQG.Phenomenology.KSWNearExtremalHawkingSpherical.horizon_splitting
#print axioms LQG.Phenomenology.KSWNearExtremalHawkingSpherical.zero_energy_wronskian
#print axioms LQG.Phenomenology.KSWNearExtremalHawkingSpherical.spherical_luminosity_coefficient
