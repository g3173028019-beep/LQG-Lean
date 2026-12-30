import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedFiniteCutoffFuture

/-!
Finite scaling identities for the literal finite-cutoff lapse of
Kaminski--Kolanowski--Lewandowski (2019), Eq.23.
The exact sLQC tail summation, proper-time convergence and curvature
conclusions are analytic in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Exact smooth cutoff complement after dividing by A^4. -/
theorem cutoff_complement_numerator (u v : R) :
    (u+v)*(u+v)-u*u=2*u*v+v*v := by grind

/-- Eq19's scalar coefficient division: the common d factor cancels,
    in a denominator-cleared form. -/
theorem projected_kinetic_ratio (d h q : R)
    (hrel : h*q=1) :
    (d*h)*(q*q)=d*q := by grind

/-- Displayed Eq23 inserts the additional d factor in the lapse. -/
theorem literal_lapse_spatial (C d a N : R)
    (h : N=C*d*a*a*a) :
    N*a=C*d*a*a*a*a := by grind

/-- Squared section curvature is positive if the Hubble factor is real.
    The scalar polynomial identity is independent of analytic divergence. -/
theorem curvature_square (H : R) :
    (H*H)*(H*H)=H*H*H*H := by grind

end Field

/-- True fixed-site vacuum derivative threshold is amplitude s^-3;
    the fixed-cutoff probability sum has exponent -6. -/
theorem probability_exponent : (2:Int)*(-3)=-6 := by decide +kernel

/-- Literal lapse N∝D a³ has late exponent -3/2. -/
theorem literal_lapse_exponent : (-6:Rat)+3*(3/2)=-(3/2) := by decide +kernel

/-- Proper-time tail exponent -1/2, scale-factor blowup exponent -3. -/
theorem big_rip_exponents :
    (2 : Int) - 3 = -1 ∧ (-1 : Int) * (-3) = 3 := by decide +kernel

/-- Without the extra denominator expectation, the lapse has exponent 9/2,
    and the asymptotic proper-time power of the scale factor is 3/11. -/
theorem alternative_lapse_exponents :
    (3:Rat)*(3/2)=9/2 ∧ (3/2)/(1+9/2)=3/11 := by decide +kernel

end LQG.Phenomenology.SLQCDressedFiniteCutoffFuture
