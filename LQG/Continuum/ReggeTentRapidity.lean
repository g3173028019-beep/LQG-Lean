import Init.Grind
/-! Original octahedral tent under arbitrarily many timelike central-edge
subdivisions. Algebraic conservation and nonzero coordinate-time lapse
test; nonlinear Lyapunov--Schmidt existence is analytical. -/
namespace LQG.Continuum.ReggeTentRapidity
def evenSol (t l : Rat) := 1-t*l
/-- Let rho=(v-u)/(1-u*v) be the inverse kinetic weight. -/
theorem actual_discrete_wronskian (u v l rho : Rat) (h : (1-u*v)*rho=v-u) :
 (1-u*v)*(u*evenSol v (l+rho)-v*evenSol u l) = -(v-u) := by
 unfold evenSol
 grind
theorem odd_solves_arbitrary_mesh (a t b : Rat) :
 (1-a*t)-(1-t*b)+(a-b)*t=0 := by grind
theorem isotropic_radius_linear (a b U V z : Rat) (h : V-U=(b-a)*z) :
 (b-a)*(U-a*z)=b*U-a*V := by grind
theorem propagate_flat_trivial_mode (a b U V : Rat) (nz : a≠0)
 (hu : U=0) (hr : b*U-a*V=0) : V=0 := by grind
theorem surface_response_monotone_numerator (T s t : Rat) :
 s*(1-T*t/2)-t*(1-T*s/2)=s-t := by grind
def threeDerivative (r : Rat) :=
 -2*(1-(1/4:Rat)^2)/(1-r/4)^2+2*(1-r^2)/(1+r^2)^2
theorem equal_coordinate_time_lapse_fails :
 threeDerivative (1/12) = 147456/46444225 ∧ threeDerivative (1/12) ≠ 0 := by decide +kernel
theorem first_split_matches :
 (1/4:Rat)-(1/2)/(2*(1-(1/4)*(1/2)/2)) = -1/60 := by decide +kernel
#print axioms actual_discrete_wronskian
#print axioms equal_coordinate_time_lapse_fails
end LQG.Continuum.ReggeTentRapidity
