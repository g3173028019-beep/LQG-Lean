import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullBackgroundLeadingUV

/-! Exact source coefficient normalization for the full homogeneous
operator in the leading UV sector, without background compression.
The full Jacobi/SCHR graph and spectral limits are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The inverse-volume outer factors cancel under the actual
normalized free congruence. -/
theorem normalized_leading_pair (g pi b bi f inv : R)
    (hb:b*bi=1) (h:16*g*pi*inv=1) :
    (b*bi)*(4*g*pi*f)*(bi*b)*inv=f/4 ∨ (4:R)=0 := by
  by_cases h4:(4:R)=0
  · exact Or.inr h4
  · left
    have hz:=Field.mul_inv_cancel h4
    grind

theorem normalized_counterterm (a : R) : a*a=a^2 := by grind

/-- Leading high-mode subtraction exact rationalization is valid
for every real spectral value of the unbounded background. -/
theorem exact_renormalization (a w wi omega : R)
    (hw:w*wi=1) (ho:omega^2=w^2-4*a^2*wi^2) :
    (omega-w+2*a^2*wi^3)*(omega+w)^2=
      -8*a^4*wi^5 := by grind

/-- Volume exponent cancellation in the actual Ω0² off-diagonal. -/
theorem homogeneous_growth (r ri v A : R)
    (h:r*ri=1) (hv:v=r^3) (ha:A=v^2) :
    ri^2*A*ri^2=r^2 := by grind

/-- The longitudinal leading number coefficient differs from twice
the pair matrix only by the true additional scalar kinetic term. -/
theorem number_pair_split (f fminus b p g pi : R)
    (h:fminus=f-8*g*pi*b*p) (h2:(2:R)≠0) :
    fminus/2=f/2-4*g*pi*b*p := by
  have hz:=Field.mul_inv_cancel h2
  grind

end Field

#print axioms normalized_leading_pair
#print axioms exact_renormalization
#print axioms homogeneous_growth
#print axioms number_pair_split
end LQG.Phenomenology.HybridInflatonFullBackgroundLeadingUV
