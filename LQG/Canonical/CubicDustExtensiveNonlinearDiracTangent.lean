import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustExtensiveNonlinearDiracTangent
theorem rankDegreeCount (v s : Nat) (hs : 2*s≤4*v) :
    8*v-(4*v-2*s)=4*v+2*s := by omega

theorem reducedRankCount (v s : Nat) (hs : 2*s≤4*v) :
    12*v-2*s-2*(4*v-2*s)=4*v+2*s := by omega

section Ring
variable {R : Type} [CommRing R]
/-- Schur reduction is the tangent cancellation for the original
field-dependent combination when its pivot equation is solved. -/
theorem tangentBlockCancel (a b c d k : R)
    (hp : a*k=b) (hsc : d-c*k=0) :
    b-a*k=0 ∧ d-c*k=0 := by grind
end Ring

#print axioms rankDegreeCount
#print axioms reducedRankCount
#print axioms tangentBlockCancel
end LQG.Canonical.CubicDustExtensiveNonlinearDiracTangent
