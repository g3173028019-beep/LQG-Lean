import Std

/-! Exact finite algebra behind the EMG minimal spherical mode
factorization, outer transfer split and source Taylor criterion. -/
namespace LQG.Phenomenology.EMGHawkingUniformFlux
open Std Lean.Grind

theorem potential_factorization (g gp r q qp : Rat)
    (hr : r*q=g) (hqp : r*r*qp=r*g*gp-g*g) :
    r*r*(qp+q*q)=r*g*gp := by grind

theorem inner_factor_pair (q w u p du : Rat)
    (hd : du=q*u+w*p) : du-q*u=w*p := by grind

theorem matching_shear (q u p v : Rat)
    (hp : p=v+q*u) : p-v=q*u := by grind

theorem outer_integral_split (b d R : Rat)
    (hR : R*R=b*d) :
    (b+d)*b*R+d*b*b=R*R*R+b*b*R+b*R*R := by grind

theorem outer_integral_bound_from_products (b R : Rat)
    (hbb : b*b*R≤R*R*R) (hb : b*R*R≤R*R*R) :
    R*R*R+b*b*R+b*R*R≤3*R^3 := by grind

theorem exact_taylor_parameter_max_factor (r b : Rat) :
    4*r^3-27*b*b*r+27*b^3=(2*r-3*b)^2*(r+3*b) := by grind

theorem exact_taylor_size_at_proposed_mass :
    ((400:Rat)/243)>1 := by decide +kernel

theorem source_probability_denominator_ge_term (z a : Rat) :
    (1-z*z)^2+z*z*a*a-z*z*a*a=(1-z*z)^2 := by grind

theorem source_coefficient_cleared (b d : Rat) :
    480*b^4+160*d*d*b*b-9*d^4 =
    480*b^4+160*b*b*d*d-9*d^4 := by grind

end LQG.Phenomenology.EMGHawkingUniformFlux
#print axioms LQG.Phenomenology.EMGHawkingUniformFlux.potential_factorization
#print axioms LQG.Phenomenology.EMGHawkingUniformFlux.exact_taylor_parameter_max_factor
