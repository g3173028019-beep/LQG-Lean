import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantOddScalarExtensions

/-! Exact sign algebra for the symmetry-preserving ± parity
von Neumann choices of the genuine scalar-multiplied odd
coefficient. The Hilbert deficiency argument is analytic. -/
section Ring
variable {R : Type} [CommRing R]

/-- Graph(u, σPu) is invariant under parity for both σ=±1. -/
theorem parity_graph_sign (sig u : R) (hs : sig^2=1) :
    sig*(sig*u)=u := by grind

/-- Its signed deficiency action anticommutes with parity. -/
theorem parity_extension_action (sig i u : R) (hs : sig^2=1) :
    i*(sig*u)= -(-sig*i*u) ∧
    -sig*i*(sig*u)= -(i*u) := by grind

/-- Complex conjugation fixes the real graph sign and reverses
the imaginary deficiency action; no sign is selected. -/
theorem reality_extension_action (sig i u : R) :
    (-i)*u= -(i*u) ∧ -sig*(-i)*u= -(-sig*i*u) := by grind

end Ring

theorem adjoint_tensor_witness_sign (a scalar : Rat)
    (ha:a>0) (hs:scalar>0) :
    a*scalar>0 := Rat.mul_pos ha hs

#print axioms parity_extension_action
#print axioms reality_extension_action
#print axioms adjoint_tensor_witness_sign
end LQG.Phenomenology.HybridGaugeInvariantOddScalarExtensions
