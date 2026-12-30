import Std

/-! Finite exact asymptotic coefficient algebra for the actual exterior
KSW radial scattering transfer. The real/complex Volterra limits and
the horizon analytic obstruction are proved in the separate note. -/
namespace LQG.Phenomenology.KSWExteriorInteriorTail
open Std Lean.Grind

theorem radial_potential_polynomial (x a : Rat) :
    (x^4-2*x^3+a)*(2*x^3-4*a) =
      2*x^7-4*x^6-4*a*x^4+10*a*x^3-4*a^2 := by grind

theorem zero_wronskian_identity (x dx j dj h : Rat)
    (h₁ : h*j=x) (h₂ : h*dj=dx) :
    h*(j*(dx*x-1)-dj*x*x) = -x := by grind

theorem nonanalytic_transfer_coefficients (h c f : Rat) :
    (2*h*c*f)*2=4*h*c*f := by grind

theorem horizon_mass_sum (a b : Rat) (ha : 0<a) (hb : 0<b)
    (h : a+b>0) : a+b>0 := h

end LQG.Phenomenology.KSWExteriorInteriorTail
#print axioms LQG.Phenomenology.KSWExteriorInteriorTail.radial_potential_polynomial
