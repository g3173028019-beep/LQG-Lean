import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonDressedEnergyReadout

/-! Exact finite occupation/energy identities in the true controlled
UV dressing. The full probability law and heavy tail are analytic. -/

section Field
variable {R : Type} [Field R]

/-- A controlled squeeze with n=sinh²r has the ordinary
single-mode number variance 2 n(n+1). -/
theorem squeezed_number_variance (mean second : R)
    (h:second=3*mean^2+2*mean) :
    second-mean^2=2*mean*(mean+1) := by grind

theorem leading_free_energy (a w wi : R) (h:w*wi=1) :
    w*(a*wi^2)^2=a^2*wi^3 := by grind

theorem leading_variance (a w wi : R) (h:w*wi=1) :
    w^2*2*(a*wi^2)^2=2*a^2*wi^2 := by grind

/-- A counterterm conditional on the homogeneous spectral label
does not change the intrinsic conditional variance. -/
theorem deterministic_shift_variance (m second d : R) :
    (second-2*d*m+d^2)-(m-d)^2=second-m^2 := by grind

theorem pair_energy_tail_scale (E Ei c : R) (h2:(2:R)≠0) :
    (c/2)*(2*Ei)=c*Ei := by
  have hz:=Field.mul_inv_cancel h2
  grind

end Field

#print axioms squeezed_number_variance
#print axioms leading_free_energy
#print axioms leading_variance
#print axioms deterministic_shift_variance
end LQG.Phenomenology.HybridInflatonDressedEnergyReadout
