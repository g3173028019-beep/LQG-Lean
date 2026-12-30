import Init.Grind
/-! Shape-minimized electrovac horizon-area response, in each angular
harmonic, not an evaluation on undeformed coordinate spheres. -/
namespace LQG.Continuum.ReggeHorizonSusceptibility
open Std Lean.Grind
variable {R:Type} [CommRing R]
def s (A B:R):R:=(A+B)^2
def den (A B l:R):R:=l*(l+1)*s A B+4*A*B
def diagN (A B l:R):R:=
 den A B l*(A*B+B^2)^2-2*s A B*((l+1)*A*B+l*B^2)^2
def offN (A B l:R):R:=
 den A B l*((A*B+B^2)*(A*B+A^2)+s A B*(A*B))-
 2*s A B*((l+1)*A*B+l*B^2)*((l+1)*A*B+l*A^2)
/-- With A,B>0 and l≥1, the diagonal is strictly negative. -/
theorem diagonal_factor (A B l:R):
 diagN A B l= -B^2*s A B*
 (A^2*(l+1)*(l+2)+2*A*B*(l-1)*(l+2)+B^2*l*(l-1)):=by
 unfold diagN den s;grind
/-- Determinant of the physical two by two angular susceptibility
numerator. It is positive for every l≥2 and zero at l=1. -/
theorem determinant (A B l:R):
 diagN A B l*diagN B A l-(offN A B l)^2=
 (A*B)^2*(s A B)^3*(l-1)*(l+2)*den A B l:=by
 unfold diagN offN den s;grind
/-- The two distinct signs are manifest for a neutral spherical
background: sum-mode only disappears at l=1. -/
theorem neutral_channel (l p q:R):
 (1+l*(l+1))*(4*(p+q)^2+8*p*q)-2*(2*l+1)^2*(p+q)^2=
 -2*((l-1)*(l+2)*(p+q)^2+(1+l*(l+1))*(p-q)^2):=by grind
/-- Quadrupole weighting of actual integrated area divided by π in
the equal neutral binary; ∫P₂² dΩ=4π/5. -/
theorem vacuum_binary_coefficient : (-2:Rat)*(4/7)*2^2*(4/5) = -128/35:=by decide +kernel
#print axioms determinant
#print axioms neutral_channel
end LQG.Continuum.ReggeHorizonSusceptibility
