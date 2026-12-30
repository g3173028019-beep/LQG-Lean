import Std.Tactic

/-! Relational proper-time development of the actual Wilson-flat
Schwarzschild data. A material angular plaquette measures (C−1)².
Its even and odd proper-time jets resolve mass and the sign of u. -/
namespace LQG.Kinematics.SchwarzschildWilsonProperTime
open Lean.Grind
variable {R : Type} [CommRing R]

/-- On a radially geodesic shell s is constant and
u²=s²−1+2m/r. q=1/r is the material areal reciprocal. -/
theorem exact_angular_evolution (gam m s u u0 q q0 : R)
    (flat:s^2+gam^2*u0^2=1)
    (mass:u^2=s^2-1+2*m*q) (mass0:u0^2=s^2-1+2*m*q0) :
    s^2+gam^2*u^2-1=2*gam^2*m*(q-q0) := by grind

/-- Differentiating q=1/r twice with r'=u, u'=−m/r². -/
theorem reciprocal_acceleration (m u q : R) :
    -(-m*q^2)*q^2-2*u*q*(-u*q^2)=m*q^4+2*u^2*q^3 := by grind

/-- The second derivative of D² at D=0, with D=C−1 and
D'=−2 gamma² m u q². On the initial flat branch
(1+gamma²)u²=2mq. -/
theorem mass_squared_jet (m u q gam : R) (constraint:(1+gam^2)*u^2=2*m*q) :
    (1+gam^2)*2*(-2*gam^2*m*u*q^2)^2=16*gam^4*m^3*q^5 := by grind

theorem odd_jet (m u q gam : R) :
    6*(-2*gam^2*m*u*q^2)*(2*gam^2*m*(m*q^4+2*u^2*q^3)) =
       -24*gam^4*m^2*u*(m*q^6+2*u^2*q^5) := by grind

/-- No Taylor approximation is required to compare the two positive
proper-time branches: reciprocal ordering and the strict midpoint
inequality have the same sign as this factored difference. -/
theorem squared_difference (a b q : R) :
    (a-q)^2-(b-q)^2=(a-b)*(a+b-2*q) := by grind

/-- Numerator of 1/r_in+1/r_out−2/r_initial, written as
a positive sum under 0<r_in<r_out and r_in+r_out<2*r_initial. -/
theorem inverse_midpoint_numerator (a b r : R) :
    2*(r*(a+b)-2*a*b)=(2*r-a-b)*(a+b)+(a-b)^2 := by grind

/-- A stationary Schwarzschild time changes the lapse AND shift:
X=s n−u e has completely different effect from n. -/
theorem stationary_threading (s u : R) :
    s*u+(-u)*s=0 ∧ -(s*s)+(-u)^2= -(s^2-u^2) := by constructor <;> grind

#print axioms exact_angular_evolution
#print axioms mass_squared_jet
#print axioms odd_jet
#print axioms inverse_midpoint_numerator
end LQG.Kinematics.SchwarzschildWilsonProperTime
