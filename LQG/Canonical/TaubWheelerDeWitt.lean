import Std
namespace LQG.Canonical.TaubWheelerDeWitt
open Lean.Grind Std
variable {F : Type} [Field F]
theorem misner_separation (p q O X Y : F) : (-2*p-q)^2-(p+2*q)^2+12*O^2*X-48*O^2*Y = 3*((p^2+4*O^2*X)-(q^2+16*O^2*Y)) := by grind
theorem liouville (h a z n f fp fpp : F) (eqn : z^2*fpp+z*fp=(z^2-n^2)*f) : -h^2*a^2*(z^2*fpp+z*fp)+a^2*h^2*z^2*f=(a*h*n)^2*f := by rw [eqn]; grind
theorem section_energy (O l m : F) : (8*O*l*m)^2+4*O^2*(2*l)^4 = 64*O^2*l^2*(m^2+l^2) ∧ (-8*O*l*m)^2+16*O^2*(2*l^2)^2 = 64*O^2*l^2*(m^2+l^2) := by constructor <;> grind
theorem horizon_areas (d l m : F) (hd : d^2=m^2+l^2) : (m+d)^2+l^2=2*d*(d+m) ∧ (m-d)^2+l^2=2*d*(d-m) ∧ ((m+d)^2+l^2)*((m-d)^2+l^2)=4*d^2*l^2 := by
 have e : l^2=d^2-m^2 := by grind
 rw [e]
 constructor
 · grind
 · constructor <;> grind
theorem symplectic_jacobian (l m d : F) (hd : d^2=m^2+l^2) : (m^2+2*l^2)+m^2=2*d^2 := by rw [hd]; grind
#print axioms misner_separation
#print axioms liouville
#print axioms horizon_areas
end LQG.Canonical.TaubWheelerDeWitt
