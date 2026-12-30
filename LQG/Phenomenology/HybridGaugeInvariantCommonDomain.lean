import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantCommonDomain

/-! Exact reduced-row and conjugation identities used in the
weighted resolvent estimate of the original Ω₀² and Λ₀. The
analytic companion proves the positive-volume-moment obstruction
for the full inverse sandwich, not a finite-matrix substitute. -/
section Ring
variable {R : Type} [CommRing R]

/-- Exact first-order decomposition of the conjugated true Jacobi
row; the sum of the two coefficients is its only order-zero term. -/
theorem conjugated_row_decomposition (ap am u v w : R) :
    ap*w+am*u=ap*(w-v)+am*(u-v)+(ap+am)*v := by grind

/-- Exact switching identity in the actual Green row when m=n+1
moves from the upper to the lower half of the split sum. -/
theorem matching_green_boundary (dn dnext un unext left right atom : R)
    :
    (dnext*(left+unext*atom)+unext*(right-dnext*atom)) -
      (dn*left+un*right) =
      (dnext-dn)*left+(unext-un)*right := by grind

/-- Resolvent difference identity for the conjugation correction.
No commutativity is needed for the actual operator version, proved
by multiplication in the analytic argument. -/
theorem correction_factoring (r i k : R) (h : i*(1+k)=1) :
    r*i-r = -r*i*k := by grind

end Ring

section Rat
theorem weighted_edge_inequality (a b d : Rat)
    (h : d=2*(a*a+b*b)-(a+b)*(a+b)) :
    d=(a-b)*(a-b) := by grind

/-- The common-domain exponent is genuinely higher than the
published odd sandwich's inner volume factor. -/
theorem original_volume_power_gap (p q : Rat)
    (hp : p=4/3) (hq : q=2/3) :
    p-q=2/3 ∧ 0<p-q := by grind

end Rat

#print axioms conjugated_row_decomposition
#print axioms matching_green_boundary
#print axioms correction_factoring
end LQG.Phenomenology.HybridGaugeInvariantCommonDomain
