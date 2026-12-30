import Std

/-! Finite exact algebra for synchronous massive scalar clouds on the
actual symmetric rotating effective LQG black-hole metric.
The radial index and Coulomb tower proof is in the companion note. -/
namespace LQG.Phenomenology.RotatingLQGSynchronizedScalarClouds
open Std Lean.Grind

theorem synchronous_frequency (w P PH a m : Rat) (h:w*PH=a*m) :
    w*P-a*m=w*(P-PH) := by grind

theorem outer_horizon_factor (h M a hp hm : Rat)
    (hs:hp+hm=2*M) (hq:hp*hm=a*a) :
    h*h-2*M*h+a*a=(h-hp)*(h-hm) := by grind

-- P(y)-P_H=h²-h_+², and the synchronized radial numerator
-- removes one zero of Delta at the strictly nondegenerate horizon.
theorem synchronized_radial_factor (h hp w : Rat) :
    (w*(h*h-hp*hp))^2 =
      w*w*(h-hp)*(h-hp)*(h+hp)*(h+hp) := by grind

theorem regularized_horizon_ratio (h hp hm w : Rat) :
    (w*w*(h-hp)*(h+hp)*(h+hp))*(h-hp) =
      (w*(h*h-hp*hp))^2 := by grind

theorem angular_real_shift (m a w : Rat) :
    (m-a*w)^2-m*m=a*a*w*w-2*a*m*w := by grind

-- After the exact radial Liouville transformation the O(1/y)
-- term is the physical Coulomb attraction fixed by ADM mass.
theorem coulomb_tail_coefficient (mu2 w2 delta M z : Rat)
    (h:mu2=w2+delta) :
    mu2*(1+2*M*z)-w2*(1+4*M*z)=
      delta-2*M*(w2-delta)*z := by grind

theorem spectral_mass_monotone (d1 d2 b2 c1 c2 r2 : Rat)
    (hd:d1<d2) (hb:0<b2) (hc:c1≤c2) (hr:0<r2) :
    (d1*b2+c1)*r2 < (d2*b2+c2)*r2 := by
  have hx : 0<d2-d1 := by grind
  have hp := OrderedRing.mul_pos hx hb
  have he : 0≤c2-c1 := by grind
  have hpos : 0<(d2-d1)*b2+(c2-c1) := by grind
  have hf := OrderedRing.mul_pos hpos hr
  grind

theorem coulomb_mass_square (M w n d : Rat)
    (h:n*d=M*w*w) : n*n*d*d=M*M*w*w*w*w := by grind

end LQG.Phenomenology.RotatingLQGSynchronizedScalarClouds
#print axioms LQG.Phenomenology.RotatingLQGSynchronizedScalarClouds.synchronized_radial_factor
#print axioms LQG.Phenomenology.RotatingLQGSynchronizedScalarClouds.coulomb_tail_coefficient
#print axioms LQG.Phenomenology.RotatingLQGSynchronizedScalarClouds.spectral_mass_monotone
