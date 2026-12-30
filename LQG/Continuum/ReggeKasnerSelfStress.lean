import Init.Grind
/-! Original lapse/shift source of a true gravitational wave; compact
standing versus unbalanced quadratic continuation. -/
namespace LQG.Continuum.ReggeKasnerSelfStress
theorem mixed_tracefree_source (ut ux : Rat) :
  ut^2+ux^2 = (ut+ux)^2-2*ut*ux := by grind
theorem raw_triangle_controls :
 (1/4:Rat)*((1:Rat)^2+2^2)/2=5/8 ∧
 (1/4:Rat)*(-2*1*2)= -1 ∧ (6:Rat)*(-8/3)= -16 := by decide +kernel
theorem standing_quadrature (t u v a k : Rat)
   (h : t*a+v+t*k^2*u=0) :
   2*(u*v+t*v^2+t*u*a)=2*t*(v^2-k^2*u^2) := by grind
theorem spectral_flux_sign (u up v vp w : Rat) (h : u*vp-up*v=w) :
  up*v-vp*u = -w := by grind
#print axioms standing_quadrature
#print axioms raw_triangle_controls
end LQG.Continuum.ReggeKasnerSelfStress
