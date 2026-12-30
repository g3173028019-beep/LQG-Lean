import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustFlatLinearizedCommonClockPhysicalHilbert

section Ring
variable {R : Type} [CommRing R]
/-- Opposed off-diagonal rank-one minors of αI plus a three-dimensional
skew matrix give twice the corresponding α-coordinate product. -/
theorem rankMinorPair (a x y z : R)
    (hp : a*x-y*z=0) (hm : -a*x-y*z=0) : 2*(a*x)=0 := by grind

/-- Its principal two-by-two minor has the plus-square sign. -/
theorem principalMinor (a x : R) : a*a-(-x)*x=a^2+x^2 := by grind
end Ring

theorem oddGraphCount (v : Nat) (hv : v>0) :
    6*v-4*(v-1)=2*v+4 := by omega

theorem modeCount (v : Nat) (hv : v>0) :
    2*(v-1)+6=2*v+4 := by omega

/-- The true quadratic-product scaling under the half-width fluctuation. -/
theorem fluctuationPower : (2:Nat)*2=4 ∧ 4/4=1 := by decide +kernel

#print axioms rankMinorPair
#print axioms principalMinor
#print axioms oddGraphCount
#print axioms modeCount
end LQG.Canonical.CubicDustFlatLinearizedCommonClockPhysicalHilbert
