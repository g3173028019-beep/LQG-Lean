import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModestoScalarRunningLove

/-!
Finite denominator-cleared Frobenius coefficient algebra for the exact
self-dual LQBH minimally coupled scalar static radial problem.
The exterior horizon boundary value and all-multipole leading result
are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Factorized product of the two horizons. -/
theorem delta_factor (r rp rm : R) :
    (r-rp)*(r-rm)=r*r-(rp+rm)*r+rp*rm := by grind

/-- Indicial root difference at multipole ell. -/
theorem indicial_difference (l n : R) :
    (l-n)*(l-n+1)-l*(l+1)=n*(n-2*l-1) := by grind

/-- Dipole first coefficient: 2 c1=-(S+4q). -/
def dipoleC1x2 (S q : R) : R := -(S+4*q)
def dipoleC2 (S q : R) : R := q*S+3*q*q

theorem dipole_second_row_cleared (S q : R) :
    -2*dipoleC2 S q=2*q*dipoleC1x2 S q+2*q*q := by
  unfold dipoleC2 dipoleC1x2
  grind

theorem dipole_resonance (S q : R) :
    (S+4*q)*dipoleC2 S q+q*q*dipoleC1x2 S q
      =q*(S+2*q)*(S+4*q) := by
  unfold dipoleC2 dipoleC1x2
  grind

/-- Quadrupole rows with denominators cleared independently. -/
def quadC1 (S q : R) : R := -S-3*q
def quadC2x6 (S q : R) : R := S*S+15*S*q+32*q*q
def quadC3x3 (S q : R) : R := -q*(S*S+12*S*q+23*q*q)
def quadC4x12 (S q : R) : R := q*(S*S*S+21*S*S*q+122*S*q*q+180*q*q*q)

theorem quadrupole_rows (S q : R) :
    -quadC2x6 S q=(S+12*q)*quadC1 S q+4*q*q ∧
    -2*quadC3x3 S q=2*q*quadC2x6 S q+6*q*q*quadC1 S q ∧
    -quadC4x12 S q=(S+12*q)*quadC3x3 S q+3*q*q*quadC2x6 S q := by
  unfold quadC1 quadC2x6 quadC3x3 quadC4x12
  constructor
  · grind
  · constructor <;> grind

theorem quadrupole_resonance_cleared (S q : R) :
    (S+3*q)*quadC4x12 S q+4*q*q*quadC3x3 S q
      =q*(S+2*q)*(S+7*q)*(S*S+15*S*q+32*q*q) := by
  unfold quadC4x12 quadC3x3
  grind

/-- The ADM coefficient and time-falloff coefficient differ by 4q. -/
theorem asymptotic_mass_coefficients (S q : R) :
    (S+2*q)-(S-2*q)=4*q := by grind

end Field

/-- All-multipole leading dipole and quadrupole factors, from the
    normalized Legendre polynomial constant coefficient. -/
theorem small_polymer_dipole_factor :
    (2:Rat)*1*2/(3*2*2)=1/3 := by decide +kernel

theorem small_polymer_quadrupole_factor :
    (2:Rat)*2*3/(5*6*6)=1/15 := by decide +kernel

end LQG.Phenomenology.ModestoScalarRunningLove
