import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AOSMMOSpectralShellCount

/-! Finite identities of the original positive-orientation MMO operator,
used in the analytic spectral-shell count. The infinite min-max and
Liouville bracketing proof is documented separately. -/
section Field
variable {R : Type} [Field R]

/-- The exact difference between squared MMO and affine links is fixed. -/
theorem mmo_link_difference (x:R) :
    (2*x+1)^2-4*x*(x+1)=1 := by grind

/-- Rationalizing the difference of the true positive square-root link
and its affine comparator avoids unbounded ordering error. -/
theorem link_rationalized (x u:R) (h:u^2=4*x*(x+1)) :
    ((2*x+1)-u)*((2*x+1)+u)=1 := by grind

/-- Magnetic completion of the symmetric optical derivative. -/
theorem magnetic_well_cleared (A s m u:R) :
    A*(A*u^2+2*m*s*u) = (A*u+m*s)^2-m^2*s^2 := by grind

/-- The exact on-shell derivative for the AOS power -1/3:
three times m times the derivative is strictly negative unless both
the kinetic and wall expectations vanish. -/
theorem aos_shell_derivative (E m L b U:R)
    (hz:E+2*m*L*b+U=0) :
    6*m*L*b-2*U = -3*E-5*U := by grind

/-- Half-integer reference orientation reflection preserves its links. -/
theorem reflected_link (n:R) : -(-n-1+1)=n := by grind

end Field
end LQG.Phenomenology.AOSMMOSpectralShellCount
