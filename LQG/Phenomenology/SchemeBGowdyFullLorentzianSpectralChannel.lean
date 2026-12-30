import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyFullLorentzianSpectralChannel

/-! Exact original three-direction Lorentzian spectral form from the
large-volume character-channel construction. The actual full
noncompact spectral convergence is analytic in the companion. -/

section Field
variable {R : Type} [Field R]

theorem directional_sum (p s t : R) :
    p*(p+s)+p*(p+t)+(p+s)*(p+t)=
      3*p^2+2*p*(s+t)+s*t := by grind

theorem discriminant (s t : R) :
    (s+t)^2-3*s*t=s^2-s*t+t^2 := by grind

/-- Form written without division, valid over any field. -/
theorem complete_square (p s t : R) :
    3*(3*p^2+2*p*(s+t)+s*t)=
      (3*p+s+t)^2-(s^2-s*t+t^2) := by grind

theorem root_certificate (p s t q : R)
    (hr:3*p+s+t=q) (hq:q^2=s^2-s*t+t^2)
    (h3:(3:R)≠0) :
    3*p^2+2*p*(s+t)+s*t=0 := by
  have hz:=Field.mul_inv_cancel h3
  grind

theorem root_slope (p s t q d : R)
    (hr:3*p+s+t=q) :
    -d*(6*p+2*(s+t))= -2*d*q := by grind

theorem slope_square (s t p d : R)
    (h:3*p^2+2*p*(s+t)+s*t=0) :
    (d*(6*p+2*(s+t)))^2=4*d^2*(s^2-s*t+t^2) := by grind

theorem finite_difference_normalization (r ri a u : R)
    (hr:r*ri=1) :
    a*r*(2*ri*u)=2*a*u := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem anisotropy_sum_squares (s t : R) :
    2*(s^2-s*t+t^2)=s^2+t^2+(s-t)^2 := by grind

theorem nonnegative_discriminant (s t : R)
    (hs:0≤s^2) (ht:0≤t^2) (hd:0≤(s-t)^2) :
    0≤s^2-s*t+t^2 := by grind

end Ordered

#print axioms directional_sum
#print axioms complete_square
#print axioms root_certificate
#print axioms root_slope
#print axioms slope_square
end LQG.Phenomenology.SchemeBGowdyFullLorentzianSpectralChannel
