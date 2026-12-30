import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEBianchiIIWallPhysicalDelay

/-! Exact Kasner momentum reflection and scalar-clock time-shift
algebra for the original Bianchi II limiting wall. The analytic
reflection phase and physical packet estimates accompany this leaf. -/

section Field
variable {R : Type} [Field R]

def kinetic (p q r:R) : R := p*q+p*r+q*r

theorem actual_wall_reflection_invariant (p q r:R) :
    kinetic (-p) (q+2*p) (r+2*p)=kinetic p q r := by
  simp only [kinetic]
  grind

theorem reflected_sum (p q r:R) :
    -p+(q+2*p)+(r+2*p)=(p+q+r)+2*p := by grind

theorem directional_momentum_map (p k l:R) :
    p=-(-p) ∧ -p+k=(p+k)+2*(-p) ∧
      -p+l=(p+l)+2*(-p) := by
  constructor
  · grind
  · constructor <;> grind

theorem kasner_constraint_numerator (p q r:R) :
    (p+q+r)^2-(p^2+q^2+r^2)=2*kinetic p q r := by
  simp only [kinetic]
  grind

/-- Cleared normalization of the leading digamma correction:
−1/(12(i p/2)^2)=1/(3 p²). -/
theorem leading_phase_coefficient (p:R) :
    -(12*(-p^2))=4*(3*p^2) := by grind

end Field

end LQG.Phenomenology.AWEBianchiIIWallPhysicalDelay
