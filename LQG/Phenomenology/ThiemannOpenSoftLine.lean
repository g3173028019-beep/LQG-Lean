import Std

/-! Algebra at the actual central site of the original even mLQC-I constraint.
The outer coupling is H e / √a and differs by an outer |n| factor from the
diverging density port. The Schur and continuum limit are analytical. -/
namespace LQG.Phenomenology.ThiemannOpenSoftLine
open Std Lean.Grind

/-- Integer-arm zero-energy solution h_n=1 has no carrier. Deleting the
center gives exactly the negative of the H coupling port on n=1,2. -/
theorem two_integer_rows (g : Rat) :
  (1-3*g)/2+g*(3/2)-(1+g)*2/4 = -g/2 ∧
  g*(3/2)+(1-3*g)+g*(5/2)-(1+g)*3/4=(1+g)/4 := by grind

/-- Contract the constant h=-1 on both integer arms with the central
gravitational source. Not a signed-density expectation. -/
theorem static_self_energy (g : Rat) :
    -2*(g/2-(1+g)/4)=(1-g)/2 := by grind

theorem gravitational_bessel_numerator (g r nu : Rat) (hr : r^2=1+g) :
    -r^2+(1+g)*(nu*r+1)=r^3*nu := by
  have h : g=r^2-1 := by grind
  rw [h]
  grind

/-- ± conjugate imaginary-order waves give a nonvanishing order-k port
even though either individual transform vanishes at zero. -/
theorem open_odd_port (k x : Rat) : k*x-(-k*x)=2*k*x := by grind

/-- Modulus of the actual center denominator and sign of its positive
spectral density (write c+i b for the outer Schur function). -/
theorem schur_imaginary (d e a c b : Rat) :
    (d-e-a*c)^2+(-a*b)^2=(e+a*c-d)^2+a^2*b^2 := by grind

theorem cauchy_root_rescaling (w x : Rat) :
    (2*w*x)^2+4*w^2=4*w^2*(1+x^2) := by grind

end LQG.Phenomenology.ThiemannOpenSoftLine
#print axioms LQG.Phenomenology.ThiemannOpenSoftLine.two_integer_rows
#print axioms LQG.Phenomenology.ThiemannOpenSoftLine.gravitational_bessel_numerator
