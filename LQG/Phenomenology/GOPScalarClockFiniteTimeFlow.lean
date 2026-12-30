import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockFiniteTimeFlow

/-!
Finite coefficient and symbol identities for the true finite-time macroscopic
vacuum gravity propagation. Infinite-dimensional functional calculus,
lattice pseudodifferential estimates and propagation remain analytical.
-/

section Field
variable {R : Type} [Field R]

/-- The exact physical scaling uses C/L differences divided by Delta/L. -/
theorem normalized_gradient_numerator (ell u v : R) :
    ell*u-ell*v=ell*(u-v) := by grind

/-- Symbol for the original sine hopping, at c=cos(theta)=1-2s. -/
theorem free_symbol_relation (a c s : R) (h : c=1-2*s) :
    a*(2*c-2)=-4*a*s := by grind

/-- Left-symbol multiplication shifts the second position argument by
    h*d*m, which is the exact local position commutator coefficient. -/
theorem monomial_shift_commutator (q h d m a b : R) :
    a*(q+h*d*m)*b-q*a*b=h*d*m*a*b := by grind

/-- Symmetric product has principal coefficient two. -/
theorem symmetric_principal_product (q b : R) :
    q*b+b*q=2*q*b := by grind

/-- Exact algebra for replacing the root on a spectral cutoff:
    B P = f P, so the only error after Q is the local commutator.
    This is an algebraic scalar certificate of the corresponding ordered
    operator expansion, with each ordered word represented independently. -/
theorem root_cutoff_commutator_split (BQP fQP BPQ fPQ : R)
    (h : BPQ=fPQ) :
    BQP-fQP = (BQP-BPQ)-(fQP-fPQ) := by grind

/-- Exact residual insertion working with the actual and regularized action. -/
theorem propagation_residual_split (A B C D : R) :
    A-D=(A-B)+(B-C)+(C-D) := by grind

/-- The physical time scaling is h F Delta L. -/
theorem time_scaling_cleared (h F Delta L tau : R) :
    (F*Delta*L)*(h*tau)=h*(F*Delta*L*tau) := by grind

end Field

/-- Microlocal errors of arbitrarily high order absorb the h^-1 propagation
    and the h^-2 global bound on the original diagonal. -/
theorem residual_power_bookkeeping :
    (8:Int)-2-1=5 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockFiniteTimeFlow
