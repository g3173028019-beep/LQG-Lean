import Std

/-! Finite algebra for minimal aligned Maxwell stress and test matter at
the actual mLQC-I Bianchi critical saddle. -/
namespace LQG.Phenomenology.MLQCBianchiCriticalMatterStability
open Std Lean.Grind

theorem aligned_energy_derivative (H H2 W2 a e : Rat)
    (hH2 : H2=3*H-2*a*W2) :
    (H2-3*H)*e= -2*a*W2*e := by grind

theorem aligned_density_derivative (H H2 W2 a r : Rat)
    (hH2 : H2=3*H-2*a*W2) :
    2*(H2-3*H)*r= -4*a*W2*r := by grind

theorem aligned_charge_drift_zero_sum (a r : Rat) :
    (4*a*r/3)+(-8*a*r/3)+(4*a*r/3)=0 := by grind

theorem aligned_charge_drift_nonzero (a r : Rat)
    (ha : a>0) (hr : r>0) :
    (-8:Rat)*a*r/3 < 0 := by
  have h1 := OrderedRing.mul_pos ha hr
  have h2 := OrderedRing.mul_pos (show (0:Rat)<8/3 by decide +kernel) h1
  grind

theorem aligned_bdot_pressure (rphi rE : Rat) :
    rphi+rE+(rphi+rE/3)=2*rphi+4*rE/3 := by grind

theorem critical_maxwell_growth (a w h e : Rat)
    (hh : h=2*a*w) :
    -2*a*(-w)*e=h*e := by grind

theorem test_field_sinus_energy (A B c s : Rat)
    (h : c*c+s*s=1) :
    (A*c+B*s)^2+(-A*s+B*c)^2=A*A+B*B := by grind

end LQG.Phenomenology.MLQCBianchiCriticalMatterStability
#print axioms LQG.Phenomenology.MLQCBianchiCriticalMatterStability.aligned_energy_derivative
#print axioms LQG.Phenomenology.MLQCBianchiCriticalMatterStability.test_field_sinus_energy
