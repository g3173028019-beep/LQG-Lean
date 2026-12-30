import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedProjectionFactorization

/-!
Finite coefficient checks for actual cutoff-projected Eq.19 correlations.
The fractional threshold asymptotics and the resulting failure of
late-time factorization are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Ratio of the two opposite fractional endpoint phases is minus i,
    after clearing the common positive square-root-two normalization. -/
theorem phase_ratio_numerator (I : R) (hi : I*I= -1) :
    (-I)*(1+I)=1-I := by grind

/-- Gamma(7/2)=(5/2) Gamma(5/2), denominator-cleared ratio. -/
theorem gamma_ratio_cleared (g0 g1 : R) (h : 2*g1=5*g0) :
    5*g0-2*g1=0 := by grind

/-- The exact original projected potential splits into a constant
    H^-1/2 expectation minus the cutoff complement. -/
theorem projected_potential_split (all tail rest : R)
    (h : all=tail+rest) :
    all-tail=rest := by grind

/-- The approximate Eq.21 kinetic ratio cancels the common cutoff
    denominator, in denominator-cleared form. -/
theorem factorized_ratio (d h q : R) (hi : h*q=1) :
    (d*h)*(q*q)=d*q := by grind

end Field

/-- Twice-exponents of the two exact mixed moments. -/
theorem mixed_exponent_numerators :
    (2:Int)*(-6)-1= -13 ∧ (2:Int)*(-6)+1= -11 := by decide +kernel

/-- Kinetic coefficient ratio grows with one power of s. -/
theorem kinetic_ratio_exponent :
    (-11:Int)-(-13)=2 := by decide +kernel

/-- The magnitude coefficient 2/5 is the half-integer Gamma recurrence. -/
theorem gamma_ratio_rational :
    (2:Rat)/5 * (5/2)=1 := by decide +kernel

end LQG.Phenomenology.SLQCDressedProjectionFactorization
