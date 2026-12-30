import Std
/-! Finite determinant and ordered-response identities in the mixed
spherical-horizon transfer. The continuum Gaussian and Laplace limit
in the companion is analytical, not postulated in this leaf. -/
namespace LQG.Phenomenology.HorizonThermalVolumeEcho
open Std Lean.Grind
variable {R : Type} [CommRing R]
abbrev V (R:Type) := R × R × R
def plus (a b:V R) : V R := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def minus (a b:V R) : V R := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def tri (a b c:V R) :R := a.1*(b.2.1*c.2.2-b.2.2*c.2.1)
    - a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)

/-- Change of true bridge modes. Division by the common factors is
left out, so this is valid also in a general commutative ring. -/
theorem transverse (s u v:V R) :
    tri (plus s u) (minus s u) (minus v s) = -2*tri s u v := by
  dsimp [tri,plus,minus];grind

/-- At the principal commuting level only a product of small deviations
remains in the difference of two differently routed Fricke responses.
The genuine quantum version uses the symmetrised operator product. -/
theorem crossing (x y w a b c d q:R) :
    (2*q*x+y*w-a*b-c*d)-(2*q*w+x*y-a*c-b*d)=
      2*(q-1)*(x-w)+(y-2)*(w-x)+(a-d)*(c-b) := by grind

/-- Conditional transverse determinant: angular 1D Gaussian and 2D
radial-square moments give the even factorial at every order. -/
def oneDMoment : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)*oneDMoment n
def twoDRadial : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+2)*twoDRadial n
def evenFactorial : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+2)*(2*n+1)*evenFactorial n
theorem all_laplace (n:Nat) : oneDMoment n * twoDRadial n=evenFactorial n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [oneDMoment,twoDRadial,evenFactorial];grind
end LQG.Phenomenology.HorizonThermalVolumeEcho
#print axioms LQG.Phenomenology.HorizonThermalVolumeEcho.transverse
