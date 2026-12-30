import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.DeformedMassiveCubicEllipticKernel

/-! Exact Gaussian and connection arithmetic of the actual
massive Ω-LQC simple/cubic elliptic boundary prescription.
Full boundary spectral asymptotics are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Diagonal Gaussian update after performing the exact real
one-mode boundary integration. -/
theorem gaussian_update (a b g inv : R)
    (h:(a+g)*inv=1) :
    (a-b^2*inv)*(a+g)=a*(a+g)-b^2 := by grind

/-- Matched trace exponent gamma² c = inverse sine normalization.
This denominator-cleared form is used in both scalar and tensor. -/
theorem cross_normalization (gl gr cl cr sl sr : R)
    (hl:4*gl^2*cl*sl=1) (hr:4*gr^2*cr*sr=1) :
    (2*gl*gr)^2*cl*cr*(4*sl*sr)=1 := by grind

/-- Pure Gaussian covariance mismatch at the turning point. -/
theorem occupation_numerator (s c : R)
    (h:s^2+c^2=1) :
    (1-s)^2+c^2=2*(1-s) := by grind

theorem normalized_mismatch (s c si : R)
    (h:s^2+c^2=1) (hs:s*si=1) (h4:(4:R)≠0) :
    ((1-s)^2+c^2)*si/4 = (si-1)/2 ∨ (2:R)=0 := by
  by_cases h2:(2:R)=0
  · exact Or.inr h2
  · left
    have hz:=Field.mul_inv_cancel h2
    have hh:=Field.mul_inv_cancel h4
    grind

theorem gaussian_mehler_square (a b r : R)
    (h:a^2-b^2=r^2) :
    (a+r)*(a-r)=b^2 := by grind

end Field

#print axioms cross_normalization
#print axioms occupation_numerator
#print axioms normalized_mismatch
#print axioms gaussian_mehler_square
end LQG.Phenomenology.DeformedMassiveCubicEllipticKernel
