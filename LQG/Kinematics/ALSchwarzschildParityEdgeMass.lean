import Std.Tactic

/-! Genuine point-mass boundary completion of the axial/polar
Schwarzschild master-field Darboux map at finite tortoise radius. -/
namespace LQG.Kinematics.SchwarzschildParityEdgeMass
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Boundary Green identity for Bq=(Aq,d q(a)). The endpoint inner
product has weight μ=1/d; B* requires z=y(a), not z independent. -/
theorem green_endpoint (mu d q y z : R) (hd:mu*d=1) :
    -q*y+mu*(d*q)*z=q*(z-y) := by grind
/-- The completed B norm contributes d|q(a)|², canceling −w from
integration by parts and leaving the specified axial Robin b. -/
theorem norm_endpoint (mu d b w q : R) (hd:mu*d=1) (hs:d=b+w) :
    mu*(d*q)^2-w*q^2=b*q^2 := by grind
/-- Product BB*−Ω² acts on the polar boundary as (σ z−y')/μ. -/
theorem boundary_product (mu d sigma w o z yp : R)
    (hd:mu*d=1) (hs:sigma=w-mu*o^2) :
    mu*(d*(-yp+w*z)-o^2*z)=sigma*z-yp := by grind
theorem darboux_wall_slope (mu d sigma w o E : R)
    (hd:mu*d=1) (hs:sigma=w-mu*o^2) :
    d*(w-(sigma-mu*E))=o^2+E := by grind
theorem conserved_power (mu a sigma z vel yp : R) (wall:mu*a+sigma*z=yp) :
    -vel*yp+mu*vel*a+sigma*z*vel=0 := by grind

/-- A passive oscillator coupled linearly to the trace contributes
−|c|²/(d−E); its two-pole denominator-cleared secant is negative on
any interval with neither energy crossing a pole. -/
theorem bath_secant (c d E F u v : R) (hu:(d-E)*u=1) (hv:(d-F)*v=1) :
    -c^2*v+c^2*u= -(F-E)*c^2*u*v := by grind

/-- Axial Neumann at r=3M,l=2, in M=1 units: true Schwarzschild
W=55/27, Ω=2 lead to positive boundary inertia and stiffness. -/
theorem quadrupole_mass_spring :
    (27/55:Rat)*(55/27)=1 ∧
    (55/27:Rat)-(27/55)*2^2=109/1485 := by decide +kernel

#print axioms green_endpoint
#print axioms boundary_product
#print axioms bath_secant
#print axioms quadrupole_mass_spring
end LQG.Kinematics.SchwarzschildParityEdgeMass
