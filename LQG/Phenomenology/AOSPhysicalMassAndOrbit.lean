import Std

/-! Actual AOS exterior mass, redshift and geodesic algebra.
Finite rational equalities for the original metric; asymptotic limits,
the timelike turning and optical integral are analytical. -/
namespace LQG.Phenomenology.AOSPhysicalMassAndOrbit
open Std Lean.Grind

theorem misner_sharp (d u D h : Rat) (hD : D+u=d) :
    d-u*h*h=D+u*(1-h*h) := by grind

theorem lapse_derivative (C D u h v : Rat) (ht : u*v=C*D-2*u*h+2*u*C) :
    u*(v+2*h-2*C)=C*D := by grind

theorem komar_rewrite (m u D C h f : Rat)
    (hf : D*f=C*D+2*u*(C-h))
    (hD : D≠0) :
    m*D*f=m*C*D+2*m*u*(C-h) := by grind

theorem static_orbit_limit (r e v : Rat) (h : 2*r*(v-e)=1) :
    2*r*v=1+2*r*e := by grind

theorem velocity_ratio (x q : Rat) (hx : 2*x*q=1) :
    2*x*(1+q)=1+2*x := by grind

theorem plateaux (e : Rat) (he : 0<e ∧ e<1) :
    0<e*(1-e) := by apply Rat.mul_pos he.1; grind

end LQG.Phenomenology.AOSPhysicalMassAndOrbit
#print axioms LQG.Phenomenology.AOSPhysicalMassAndOrbit.misner_sharp
#print axioms LQG.Phenomenology.AOSPhysicalMassAndOrbit.komar_rewrite
