import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyEigenstateVolumeMoments

/-! Original all-mode current higher-weight virial coefficient
algebra. Whole graph/weight bootstrap is analytic in the note. -/

section Field
variable {R : Type} [Field R]

/-- The actual rational cap weight derivative multiplier. -/
theorem capped_weight_ratio
    (x Rinv d di alpha w g : R)
    (hd:d=1+x*Rinv) (hi:d*di=1)
    (hg:g=alpha*w*di) :
    d*g=alpha*w := by grind

theorem source_eigen_row_scaled
    (n ni A H a Y E L : R)
    (hi:n*ni=1)
    (h:a*n*Y+A*H=E+n*L) :
    A*ni*H+a*Y=E*ni+L := by grind

/-- Algebraic remainder in symmetrizing the bounded capped
current, stated for the three actual ordered products. -/
theorem symmetrized_product_remainder
    (gJJ JgJ JJg : R) :
    (gJJ+2*JgJ+JJg)-4*JgJ=gJJ-2*JgJ+JJg := by grind

theorem positive_weighted_main
    (a w j y alpha q : R)
    (hq:3*q=3*alpha*w*j^2+a^2*w*y^2) :
    3*q=3*alpha*w*j^2+a^2*w*y^2 := by grind

theorem shift_recovery_sum
    (a b : R) :
    (a+b)^2+(a-b)^2=2*(a^2+b^2) := by grind

theorem weight_iteration (n ws wn : R)
    (h:wn=n*ws) : n*ws=wn := by grind

end Field

#print axioms capped_weight_ratio
#print axioms symmetrized_product_remainder
#print axioms source_eigen_row_scaled
end LQG.Phenomenology.SchemeAGowdyEigenstateVolumeMoments
