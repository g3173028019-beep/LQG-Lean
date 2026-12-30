import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockVacuumShell

/-!
Finite covariance, sum, and mean coefficient algebra for the real radial
vacuum shell. Gaussian clustering and probability convergence are proved
analytically in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Exact two-observable covariance split for centered vacuum summands. -/
theorem centered_covariance (A B a b : R) :
    (A-a)*(B-b)=A*B-a*B-A*b+a*b := by grind

/-- Centering a sum is the same as summing separately centered terms;
    it does not apply to a nonlinear absolute square root. -/
theorem integrated_centering (L0 L1 m0 m1 : R) :
    (L0+L1)-(m0+m1)=(L0-m0)+(L1-m1) := by grind

/-- Variance identity for a pair of centered energy observations. -/
theorem pair_variance_expansion (x y : R) :
    (x+y)*(x+y)=x*x+2*x*y+y*y := by grind

/-- Riemann cell weight in the original Hamiltonian prefactor:
    Delta*x/l0² = (Delta/l0)*(x/l0), denominator cleared. -/
theorem original_weight_cleared (Delta x l0 a b : R)
    (ha : l0*a=Delta) (hb : l0*b=x) :
    l0*l0*(a*b)=Delta*x := by grind

/-- If two local gradient rows have disjoint support, all cross
    symplectic terms vanish as a direct canonical block identity. -/
theorem separated_pair_cross (r0 r1 C00 C01 C10 C11 : R)
    (h00 : C00=0) (h01 : C01=0) (h10 : C10=0) (h11 : C11=0) :
    C00-r0*C10-r1*C01+r0*r1*C11=0 := by grind

end Field

/-- Crude finite near-neighbor pair-count contribution after dividing by M². -/
theorem covariance_pair_count_example :
    (100:Rat)*(2*3+1)/(100*100)=7/100 := by decide +kernel

/-- Bounding the ground contribution to the limiting root: the explicit
    positive lower bound (6/7)*sqrt(3/11) has square 108/539. -/
theorem ground_root_bound_squared :
    (6:Rat)/7*(6/7)*(3/11)=108/539 := by decide +kernel

/-- A source-type small lambda interval can therefore have a strict
    limiting mean-root gap above its Taylor sqrt(lambda). -/
theorem small_lambda_gap_squared :
    (1:Rat)/16 < 108/539 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockVacuumShell
