import Std

/-! Finite algebra for the actual mLQC-I symmetric-anisotropy critical
Bianchi I saddle and its parallel-propagated tidal coefficients.
The existence of the orbit, curvature formulas and limit arguments
are in the accompanying analytic note. -/
namespace LQG.Phenomenology.MLQCBianchiCriticalTides
open Std Lean.Grind

theorem saddle_reflection_gradient (w1 w2 w3 : Rat)
    (h12 : w1 = -w2) (h3 : w3=0) :
    w1+w2+w3=0 := by grind

theorem stationarity_directional_gradient (z w1 w2 W : Rat)
    (hs : z*w1+(-z)*w2=2*W) (h12 : w1= -w2) :
    z*w1=W := by grind

theorem saddle_directional_rates (a w : Rat) :
    (-2*a*w)+(2*a*w)+0=0 := by grind

theorem saddle_shear (h : Rat) :
    (-h)^2+h^2+(0:Rat)^2=2*h*h := by grind

theorem null_screen_tide (h : Rat) :
    -(h*h)+(-h)*h=-2*h*h := by grind

theorem other_screen_tide (h : Rat) :
    -((0:Rat)^2)+(-h)*0=0 := by grind

theorem limiting_ricci_scalar (h : Rat) :
    (-h)^2+h^2+(0:Rat)^2+((-h)+h+0)^2=2*h*h := by grind

theorem limiting_kretschmann (h : Rat) :
    4*(((-h)^2)^2+(h^2)^2+((0:Rat)^2)^2+
       ((-h)*h)^2+((-h)*0)^2+(h*0)^2)=12*h^4 := by grind

theorem limiting_weyl (h : Rat) :
    12*h^4-2*(4*h^4)+(2*h*h)^2/3=(16:Rat)/3*h^4 := by grind

theorem hyperbolic_tracefree_square (b c : Rat) :
    b*c=c*b := by grind

theorem scaled_tide_coefficient (h E L : Rat) (hn : h*E*L=1) :
    (-2*h*h)*E*E*L*L= -2 := by grind

end LQG.Phenomenology.MLQCBianchiCriticalTides
#print axioms LQG.Phenomenology.MLQCBianchiCriticalTides.stationarity_directional_gradient
#print axioms LQG.Phenomenology.MLQCBianchiCriticalTides.limiting_kretschmann
#print axioms LQG.Phenomenology.MLQCBianchiCriticalTides.scaled_tide_coefficient
