import Std

/-! The scalar-normalized Kodama energy of the actual marginal AB dust
solution. Only finite algebra is checked here; continuum ray existence,
matching, conformal infinity and redshift integration are analytical. -/
namespace LQG.Phenomenology.ABGlobalNullVisibility
open Std Lean.Grind

theorem untrapped_energy_margin (b y c : Rat)
    (hb : b<1) (hy : 1<y) (hc : c=1-b) :
    0<c ∧ 0<y-b ∧ c<y-b := by grind

theorem kodama_norm (w : Rat) :
    -1+w*w= -(1-w*w) := by grind

/-- Cancellation of the fixed-mass radial derivative in the exact
normalized Kodama energy balance. Here dtw = B ∂τw and qterm is
the positive mass-gradient Q correction in ∂τB. -/
theorem attenuation_numerator
    (w wp wrp wm mp Bdot dtw qterm : Rat)
    (hB : Bdot = -wp+qterm)
    (hw : wp=wrp+wm*mp)
    (hd : dtw= -w*wrp) :
    (-Bdot)*(1-w) - (wp+dtw)
      = -(w*wm*mp+qterm*(1-w)) := by grind

theorem attenuation_coefficient (a c L C Y : Rat)
    (hC : C=2*L*a*Y) :
    (9*c*L*a)*(4*Y)=(9*c)*(2*C) := by grind

theorem null_exit_direction (m r b Q : Rat)
    (hQ : r*Q=r-2*b*m) :
    r*Q-2*(1-b)*m=r-2*m := by grind

end LQG.Phenomenology.ABGlobalNullVisibility
#print axioms LQG.Phenomenology.ABGlobalNullVisibility.attenuation_numerator
#print axioms LQG.Phenomenology.ABGlobalNullVisibility.attenuation_coefficient
