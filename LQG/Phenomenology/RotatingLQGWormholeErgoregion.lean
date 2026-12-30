import Std

/-! Exact metric and physical radial-flux algebra for the horizonless
symmetric Brahma–Chen–Yeom rotating effective LQG object.
Global causal and wave-instability proof in the paired note. -/
namespace LQG.Phenomenology.RotatingLQGWormholeErgoregion
open Std Lean.Grind

-- M_B scaled to one; h²=y²+8A, b²=h²−6A; 2Mb=2h−6A.
theorem stationary_norm_numerator (h A a c2 : Rat) :
    (h*h-6*A+a*a*c2)-(2*h-6*A)=h*h-2*h+a*a*c2 := by grind

theorem horizon_factor (h a s : Rat) (hrel:s*s=1-a*a) :
    h*h-2*h+a*a=(h-1-s)*(h-1+s) := by grind

theorem block_determinant (P d a s : Rat) :
    -(d-a*a*s)*(P*P-a*a*d*s)*s-(a*(P-d)*s)^2 =
        -d*s*(P-a*a*s)^2 := by grind

theorem equatorial_sigma (h h0 a : Rat) :
    (h*h-3*h0*h0/4+a*a)^2-a*a*(h*h-2*h+a*a) =
      (h*h-3*h0*h0/4)^2+
      a*a*(h*h+2*h-3*h0*h0/2) := by grind

theorem equatorial_ergoregion_at_throat (h0 : Rat) (h1:0<h0) (h2:h0<2) :
    h0*h0-2*h0<0 := by
  have hn:0<2-h0 := by grind
  have hp:=OrderedRing.mul_pos h1 hn
  grind

-- At the slow prograde circular null direction Omega=(a-sqrtDelta)/(P-a sqrtDelta).
theorem slow_orbit_radial_numerator (P a u : Rat) :
    P*(a-u)-a*(P-a*u)= -u*(P-a*a) := by grind

theorem slow_orbit_polar_numerator (P a u : Rat) :
    P-a*u-a*(a-u)=P-a*a := by grind

theorem null_radial_shell (P a u e l : Rat)
    (h:P*e-a*l= -u*(l-a*e)) :
    (P*e-a*l)^2-u*u*(l-a*e)^2=0 := by grind

theorem negative_energy_radial_restoring (E P r q : Rat)
    (he:E<0) (hp:0<P) (hr:0<r) :
    2*E*P-r*q*q<0 := by
  have hne : 0< -E := by grind
  have hprod:=OrderedRing.mul_pos hne hp
  have hsq : 0≤q*q := by
    by_cases hq : 0≤q
    · exact Rat.mul_nonneg hq hq
    · have hq' : 0≤-q := by grind
      have hh := Rat.mul_nonneg hq' hq'
      grind
  have hnon:=OrderedRing.mul_nonneg (show 0≤r by grind) hsq
  grind

theorem negative_energy_polar_restoring (u v : Rat)
    (hu:0≤u) (hv:0<v) (h:u<v) : u*u-v*v<0 := by
  have hm : 0<v-u := by grind
  have hp : 0<v+u := by grind
  have hx:=OrderedRing.mul_pos hm hp
  grind

-- Two asymptotic ends use the same positive frequency norm.
theorem transparent_two_end_flux (w R T : Rat) (hw:w≠0)
    (h:w*(R-1)= -w*T) : R+T=1 := by grind

theorem outgoing_two_end_obstruction (w R T : Rat) (hw:0<w)
    (hr:0≤R) (ht:0≤T) (h:w*R= -w*T) : R=0 ∧ T=0 := by
  have hx:w*(R+T)=0 := by grind
  have hn:w≠0 := by grind
  have hz : R+T=0 := by grind
  grind

end LQG.Phenomenology.RotatingLQGWormholeErgoregion
#print axioms LQG.Phenomenology.RotatingLQGWormholeErgoregion.block_determinant
#print axioms LQG.Phenomenology.RotatingLQGWormholeErgoregion.negative_energy_radial_restoring
#print axioms LQG.Phenomenology.RotatingLQGWormholeErgoregion.transparent_two_end_flux
