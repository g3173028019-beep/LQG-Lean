import Init.Grind
/-! Finite first-variation certificates for two neutral Brill--Lindquist
ends. Smooth harmonic/KID classification and mesh convergence are analytic. -/
namespace LQG.Continuum.ReggeBinaryLapseForce
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- The axial component of the genuine static tensor after the trace
lapse equation is solved. Arguments are values, first and second
derivatives in the axial direction at a rotationally symmetric point. -/
def axial (y q dy dq d2y d2q : R) : R :=
  y*d2q + q*d2y - 4*dy*dq
theorem monopole_self (r : R) : axial r r (-r^2) (-r^2) (2*r^3) (2*r^3) = 0 := by
  unfold axial; grind
theorem midpoint (p : R) : axial 2 (1+p) 0 0 2 (2*p)=2*(1+3*p) := by
  unfold axial; grind
/-- On z=+2 and z=-2 the symmetric projection leaves f=2/3,
f'=∓5/9, f''=28/27. Clear the denominators of the true tensor. -/
theorem outside_axial (p : Rat) :
    axial (5/3) (1+2*p/3) (-(5/9)) (-(5*p/9)) (28/27) (28*p/27) =
    (28+32*p)/27 := by unfold axial; grind
theorem independent_readout (p : R) :
    3*(7+8*p)-8*(1+3*p)=13 := by grind
theorem minimax_point :
    (1+3*(-14/29) : Rat) = -(13/29) ∧
    (1+8/7*(-14/29) : Rat) = 13/29 := by decide +kernel
theorem residue_cross (a g : R) : -(3*((-a)*g))=3*a*g := by grind
theorem incompatible_end_constants (p q : Rat) (h : p+q=0)
    (h₁ : 1+p=0) (h₂ : 1+q=0) : False := by grind

#print axioms outside_axial
#print axioms independent_readout
#print axioms incompatible_end_constants
end LQG.Continuum.ReggeBinaryLapseForce
