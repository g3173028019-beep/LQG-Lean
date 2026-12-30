import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockMesoscopicBridge

/-!
Finite exact coefficient, gradient, and form-energy identities for the
mesoscopic recovery of the original scalar-clock branch. No spectral or
asymptotic Hilbert-space theorem is asserted by this leaf.
-/

section Field
variable {R : Type} [Field R]

/-- Difference residual has contributions from precisely the two endpoint errors. -/
theorem two_endpoint_error (C0 C1 l0 l1 : R) :
    (C1-C0)-(l1-l0)=(C1-l1)-(C0-l0) := by grind

/-- A fixed initial mass shift cancels from the original endpoint gradient. -/
theorem common_mass_difference (r b0 b1 c J0 J1 : R) :
    (r-b1*c+b1*J1)-(r-b0*c+b0*J0)
      = b1*(J1-c)-b0*(J0-c) := by grind

/-- Exact relative triad error at the macroscopic coordinate. -/
theorem midpoint_triad_error (x d s0 s1 : R) :
    (x+d)*s1-x*s0 = (x+d)*(s1-s0)+d*s0 := by grind

/-- Bilinear form-energy error decomposition. -/
theorem form_error_split (E E0 B B0 : R) :
    E*B-E0*B0 = (E-E0)*B+E0*(B-B0) := by grind

/-- The exact gravitational product coefficient is the sum of two ordered terms. -/
theorem symmetrized_form_coefficient (f d a b : R) :
    f*d*(a+b)=f*d*a+f*d*b := by grind

/-- Cubic radius profile yields the exact difference quotient numerator. -/
theorem cubic_profile_difference (x d : R) :
    (x+d)*(x+d)*(x+d)-x*x*x=d*(3*x*x+3*x*d+d*d) := by grind

/-- In the square-root bound, multiplying by the sum of roots gives
    exactly the difference of radicands. -/
theorem sqrt_difference_cleared (u v : R) :
    (u-v)*(u+v)=u*u-v*v := by grind

end Field

/-- At alpha=2/3 the single gradient residual exponent is -1/3. -/
theorem mesoscopic_local_exponent :
    (1:Rat)/3-2/3 = -(1/3) := by decide +kernel

/-- Number of sites, two powers of local error, and two powers of
    the window R^(-1/12) give total probability exponent -1/6. -/
theorem mesoscopic_uniform_window_exponent :
    (1:Rat)-2/3+2*(1/3-2/3)+2*(1/12)=-(1/6) := by decide +kernel

/-- The mesoscopic interval is nonempty. -/
theorem mesoscopic_fraction_example :
    (5:Rat)/9 < 2/3 ∧ (2:Rat)/3 < 1 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockMesoscopicBridge
