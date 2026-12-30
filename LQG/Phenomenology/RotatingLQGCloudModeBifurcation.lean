import Std

/-! Exact finite complex-pair algebra for the actual synchronized
scalar cloud's massive-field mode continuation through the horizon.
Analytic ODE/Jost/IFT proof is in the paired note. -/
namespace LQG.Phenomenology.RotatingLQGCloudModeBifurcation
open Std Lean.Grind

-- Horizon synchronization fixes actual angular frequency derivative.
theorem angular_frequency_sign_numerator (a P w m S : Rat)
    (hs:a*m=w*P) :
    2*a*a*w*S-2*a*m=2*w*(a*a*S-P) := by grind

theorem angular_frequency_strict (a2 P w S : Rat)
    (ha:0≤a2) (hp:a2<P) (hw:0<w) (hs:S≤1) :
    2*w*(a2*S-P)<0 := by
  have h1:0≤1-S := by grind
  have h2:=OrderedRing.mul_nonneg ha h1
  have h3:0<P-a2*S := by grind
  have h4:=OrderedRing.mul_pos hw h3
  grind

-- The exact derivative of the Wronskian matching function is
-- Iw-i H, H positive horizon absorption coefficient.
theorem complex_match_conjugate (Iw H Is : Rat) :
    Iw*(-Is*Iw)+H*(-Is*H)= -Is*(Iw*Iw+H*H) := by grind

theorem complex_match_imaginary_zero (Iw H Is : Rat) :
    Iw*(-Is*H)-H*(-Is*Iw)=0 := by grind

theorem derivative_real_numerator (Iw Is : Rat)
    (hw:Iw<0) (hs:0<Is) : 0< -Is*Iw := by
  have h:0< -Iw := by grind
  have hp:=OrderedRing.mul_pos hs h
  grind

theorem derivative_imag_numerator (H Is : Rat)
    (hh:0<H) (hs:0<Is) : -Is*H<0 := by
  have hp:=OrderedRing.mul_pos hs hh
  grind

theorem negative_mass_detuning_growth (H Is ds : Rat)
    (hh:0<H) (hs:0<Is) (hd:ds<0) :
    0<(-Is*H)*ds := by
  have hp:=OrderedRing.mul_pos hs hh
  have hd':0< -ds := by grind
  have hp2:=OrderedRing.mul_pos hp hd'
  grind

theorem negative_mass_detuning_superradiant (Iw Is ds : Rat)
    (hw:Iw<0) (hs:0<Is) (hd:ds<0) :
    (-Is*Iw)*ds<0 := by
  have hp:=derivative_real_numerator Iw Is hw hs
  have hn:0< -ds := by grind
  have hp2:=OrderedRing.mul_pos hp hn
  grind

end LQG.Phenomenology.RotatingLQGCloudModeBifurcation
#print axioms LQG.Phenomenology.RotatingLQGCloudModeBifurcation.angular_frequency_strict
#print axioms LQG.Phenomenology.RotatingLQGCloudModeBifurcation.complex_match_conjugate
#print axioms LQG.Phenomenology.RotatingLQGCloudModeBifurcation.negative_mass_detuning_growth
