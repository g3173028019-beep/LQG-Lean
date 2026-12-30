import Init.Grind
/-! Optical observables on two actual radial geodesics into a nonlinear
Gowdy true spike. Rational exponents are in affine time; the two
areal-time optical-area exponents agree even when the tides do not. -/
namespace LQG.Continuum.GowdySpikeOptics
theorem seed_lapse_derivative (t f fp fpp c : Rat)
 (h : t*fpp+fp+t*f=0) :
 t*(f^2+fp^2)+t^2*(f*fp+fp*fpp)+(f*fp+t*fp^2+t*f*fpp)*c =
 t*(fp^2*c+f^2*(1-c)) := by
 have h₁ := congrArg (fun x : Rat => t*fp*x) h
 have h₂ := congrArg (fun x : Rat => f*c*x) h
 grind
theorem center_twist_primitive (t f fp fpp : Rat) (h : t*fpp+fp+t*f=0) :
 4*t*f+2*t^2*fp+4*fp+4*t*fpp = 2*t^2*fp := by
 have h₁ := congrArg (fun x : Rat => 4*x) h
 grind
/-- The old constant orbital shear cannot affect the determinant of the
screen metric or of the transported pencil. -/
theorem shear_screen (a b q : Rat) : a*(a*q^2+b)-(a*q)^2=a*b := by grind
theorem spike_tidal_pair :
 ((-2/13:Rat)*(-2/13-1)=30/169) ∧ ((10/13:Rat)*(10/13-1)= -30/169) := by decide +kernel
theorem seed_tidal_pair :
 ((2/5:Rat)*(2/5-1)= -6/25) ∧ ((6/5:Rat)*(6/5-1)=6/25) := by decide +kernel
theorem same_areal_exponent :
 ((5/8:Rat)-5/2+1= -7/8) ∧ ((-3/8:Rat)-3/2+1= -7/8) ∧
 ((1:Rat)-7/8=1/8) := by decide +kernel
theorem different_affine_exponents :
 ((1/8:Rat)/(13/8)=1/13) ∧ ((1/8:Rat)/(5/8)=1/5) := by decide +kernel
#print axioms seed_lapse_derivative
#print axioms spike_tidal_pair
end LQG.Continuum.GowdySpikeOptics
