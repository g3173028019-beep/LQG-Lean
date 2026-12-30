import Init.Grind
/-! Exact local finite algebra for the adaptive time mesh in the closed
Regge alcove problem. Jacobi square-root expansion and distributional
refinement arguments are analytic and separated in the note. -/
namespace LQG.Continuum.ReggeTaubAdaptiveMesh
open Lean Grind

theorem radial_elimination (a b s m : Rat) (hs : s=b-a) (hm : 2*m=a+b) :
    2*(a^2+b^2)=4*m^2+s^2 := by grind

theorem routh_lapse_on_shell (d w s B : Rat) (hs : d*w=s) (hw : w^2=4*B) :
    s^2+4*d^2*B=2*d*s*w := by grind

/-- Consolidated numerator of the cubic Jacobi quadrature error.
f is the continuum Jacobi root and J its second derivative times f³. -/
theorem cubic_error (f J m H : Rat) (hf : f^2=H^2-4*m^2)
    (hJ : J= -4*H^2) :
    (-12*f^2-J)=8*(6*m^2-H^2) := by grind

theorem local_mesh_equilibrium (e ep r t : Rat)
    (h : 3*e*(1-r^2)=t*ep*(1+r^3)) :
    3*e*(1-r)*(1+r)=t*ep*(1+r^3) := by grind

#print axioms radial_elimination
end LQG.Continuum.ReggeTaubAdaptiveMesh
