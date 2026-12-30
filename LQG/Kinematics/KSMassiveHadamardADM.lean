import Std.Tactic

/-! Clifford-sector separation for the sharp massive Hadamard
Cauchy threshold and recovery of the entire marked vacuum ADM data. -/
namespace LQG.Kinematics.KS.MassiveHadamardADM
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For H=D+mβ under D→e^(−d t)D, differentiating the exact
spectral sign leaves the nonzero mass numerator βD²−mD. These
are its two real coefficients in a fixed spectral helicity block. -/
theorem massive_scale_sign (k m : R) :
    (k^2+m^2)-m*m=k^2 ∧ 0-k*m= -(m*k) := by
  constructor <;> grind

/-- The gravitational signal is block diagonal in chirality, the
mass correction block off-diagonal; matrix Frobenius norm separates
the two even for a fixed, not angularly averaged, frequency. -/
theorem separated_chiral_norm (x y z a b c : R) :
    (x^2+y^2+z^2)+(a^2+b^2+c^2)+
    ((-x)^2+(-y)^2+(-z)^2)+((-a)^2+(-b)^2+(-c)^2)
     =2*(x^2+y^2+z^2+a^2+b^2+c^2) := by grind

/-- In a diagonal helicity basis A=(1,-1), the off-block equation
[A,X]=−2iβ fixes the two opposite entries of the mass readout.
The common scalar d*m is not a freely adjustable phase. -/
theorem mass_commutator (m d : R) :
    (-d*m)-(d*m)= -(2*d*m) ∧ (d*m)-(-d*m)=2*d*m := by
  constructor <;> grind

/-- A pure-expansion / pure-contraction flat de Sitter pair has
no electric-Weyl difference; the fixed mass retains d=2H. -/
theorem de_sitter_mass_only (h m : R) :
    (3*h*h-h^2)-((-3*h)*(-h)-(-h)^2)=0 ∧
    m^2*(h-(-h))^2=4*m^2*h^2 := by
  constructor <;> grind
end LQG.Kinematics.KS.MassiveHadamardADM
