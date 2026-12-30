import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveScalarResonantFockPolarization

/-! Exact oscillator instantaneous polarization algebra and
symplectic Bogoliubov composition underlying the genuine
mode-dependent massive-tail Fock construction. -/

section Field
variable {R : Type} [Field R]

/-- Derivative of the positive frequency ω²=k²+s. -/
theorem frequency_derivative (w wi sd wd : R)
    (h:w*wi=1) (hd:2*w*wd=sd) :
    2*wd=wi*sd := by grind

theorem logarithmic_frequency (w wi sd wd : R)
    (h:w*wi=1) (hd:2*w*wd=sd) (h2:(2:R)≠0) :
    wd*wi/2=sd*wi^2/4 ∨ (4:R)=0 := by
  by_cases h4:(4:R)=0
  · exact Or.inr h4
  · left
    have hz:=Field.mul_inv_cancel h2
    have hh:=Field.mul_inv_cancel h4
    grind

/-- Exact derivative identity, denominators cleared. -/
theorem adiabatic_derivative (w wi wd sd sdd : R)
    (h:w*wi=1) (hd:2*w*wd=sd) :
    2*w^5*(sdd*wi^3-3*sd*wi^4*wd) =
      2*w^2*sdd-3*sd^2 := by grind

theorem unitary_bogoliubov_composition (a b c d : R)
    (h:a^2-b^2=1) (g:c^2-d^2=1) :
    (a*c+b*d)^2-(a*d+b*c)^2=1 := by grind

end Field

#print axioms logarithmic_frequency
#print axioms adiabatic_derivative
#print axioms unitary_bogoliubov_composition
end LQG.Phenomenology.HybridMassiveScalarResonantFockPolarization
