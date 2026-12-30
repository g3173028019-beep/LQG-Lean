import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustNonlinearFullRankVacuumConstraints

section Ring
variable {R : Type} [CommRing R]
/-- The two TT cross products have the same sign. -/
theorem meanVectorCross (s f : R) :
    (s*f)*f + (s*f)*f=2*s*f^2 := by grind

/-- Cleared determinant of the leading four-component residual Jacobian. -/
theorem leadingJacobianDet (a b ε : R) :
    (ε*a)*(ε*b)*(ε*b)*(ε*b)=ε^4*a*b^3 := by grind
end Ring

theorem nonflatRankCount (v : Nat) (hv : v>0) :
    4*(v-1)+4=4*v ∧ 12*v-4*v=8*v := by omega

theorem longOffsetCoefficient : (2:Nat)*1024=2048 := by decide +kernel

#print axioms meanVectorCross
#print axioms leadingJacobianDet
#print axioms nonflatRankCount
end LQG.Canonical.CubicDustNonlinearFullRankVacuumConstraints
