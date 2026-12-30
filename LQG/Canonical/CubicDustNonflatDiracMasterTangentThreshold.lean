import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustNonflatDiracMasterTangentThreshold
theorem residualPairs (v s : Nat) (hs : 2*s≤4*v) :
    6*v-s-(4*v-2*s)=2*v+s := by omega

theorem symmetricRank (v s : Nat) (hs : 2*s≤4*v) :
    2*(2*v+s)=4*v+2*s := by omega

section Ring
variable {R : Type} [CommRing R]
theorem oscillatorShift (w n : R) :
    w*(2*n+1)-w=2*w*n := by grind
end Ring

#print axioms residualPairs
#print axioms symmetricRank
#print axioms oscillatorShift
end LQG.Canonical.CubicDustNonflatDiracMasterTangentThreshold
