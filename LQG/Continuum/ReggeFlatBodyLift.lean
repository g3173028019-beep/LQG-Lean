import Init.Grind
/-! Second-order original longest-edge equation, with two real linear
graviton modes whose required nonlinear stationary lift does not exist. -/
namespace LQG.Continuum.ReggeFlatBodyLift
open Lean Grind

def force (b S U V : Rat) : Rat :=
 -6*b^2+(3*S+U)*b-(S*U+V*(S-U))/2
theorem discr (b S U V : Rat) :
 24*force b S U V =
 (3*S-U)^2-12*V*(S-U)-(12*b-(3*S+U))^2 := by
  unfold force
  grind

theorem physical_waves_sign (a z : Rat) (aa : 0<a) (zz : 0<z) (z1 : z≤1) :
 9*a*z -12*(a+z)<0 := by
  have nn:=OrderedRing.mul_nonneg (show 0≤a by grind) (show 0≤1-z by grind)
  grind
theorem wave_no_body_root (a z b : Rat) (aa : 0<a) (zz : 0<z) (z1 : z≤1) :
 force b (a*z) 0 (a+z)<0 := by
  have ab := OrderedRing.mul_pos aa zz
  have neg := physical_waves_sign a z aa zz z1
  have help:=OrderedRing.mul_pos ab (show 0<12*(a+z)-9*a*z by grind)
  have sq : 0 ≤ (12*b-3*(a*z))^2 := OrderedRing.sq_nonneg
  have w:=discr b (a*z) 0 (a+z)
  grind

theorem exact_flat_and_secondary_shear (b l : Rat) :
 -6*b^2+16*l*b-8*l^2 = -2*(b-2*l)*(3*b-2*l) := by grind

#print axioms wave_no_body_root
end LQG.Continuum.ReggeFlatBodyLift
