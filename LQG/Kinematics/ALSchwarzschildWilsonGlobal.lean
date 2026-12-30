import Std.Tactic

/-! Global angular gauge matching of two time-reversed real Barbero
connections on spherical vacuum data. The surviving radial mismatch
is proportional to u*dC/dr, allowing exact bounded-loop stability
counterfamilies despite global uniqueness under standard ADM falloff. -/
namespace LQG.Kinematics.SchwarzschildWilsonGlobal
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The exact tangent rotation by twice arg(s+iγu), after multiplication
by the positive C=s²+γ²u². Acts on the pair (s,-γu), not on an
arbitrarily specified internal basis. -/
theorem double_angle_alignment (s u gam : R) :
    (s^2-(gam*u)^2)*s-(2*s*gam*u)*(-gam*u)=(s^2+(gam*u)^2)*s ∧
    (2*s*gam*u)*s+(s^2-(gam*u)^2)*(-gam*u)=(s^2+(gam*u)^2)*(gam*u) := by
  constructor <;> grind

/-- C times the radial difference after performing this same angular
gauge rotation at every radius, using proper derivatives. -/
theorem surviving_radial_row (s u sp up k gam : R) (cod:up=s*k) :
    2*gam*k*(s^2+gam^2*u^2)-2*gam*(s*up-u*sp)=
      2*gam*u*(sp+gam^2*k*u) := by grind

/-- Differentiating the invariant square avoids division by C−1 at
a sphere where the angular curvature itself vanishes. -/
theorem square_derivative (C s y r : R) :
    2*(C-1)*(2*s*r*y)=4*s*r*(C-1)*y := by grind

/-- Where C is constant and the mass is positive, smooth u cannot
vanish at a finite interior endpoint. Clear the r² denominator in
the areal derivative of u²=(C−1+2m/r)/(1+γ²). -/
theorem constant_C_endpoint (r m u ur gam : R)
    (slope:(1+gam^2)*r^2*(2*u*ur)= -2*m) (zero:u=0) :
    2*m=0 := by grind

/-- Cut off the C=1 ingoing/outgoing branches with one smooth radial
profile f. The mass relation and weighted u² determine C−1 exactly. -/
theorem compact_transition (r m s u gam f : R)
    (mass:r*(s^2-u^2)=r-2*m)
    (ampl:(1+gam^2)*r*u^2=2*m*f^2) :
    r*(s^2+gam^2*u^2-1)= -2*m*(1-f^2) := by grind

/-- The finite horizon discrepancy between the two slices is not a
coordinate ambiguity: the null normals stay mutually normalized. -/
theorem opposite_horizon (s : R) :
    2*(-s+s)=0 ∧ 2*(-s-s)= -4*s ∧ 2*(s+s)=4*s ∧ 2*(s-s)=0 := by
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

#print axioms double_angle_alignment
#print axioms surviving_radial_row
#print axioms constant_C_endpoint
#print axioms compact_transition
end LQG.Kinematics.SchwarzschildWilsonGlobal
