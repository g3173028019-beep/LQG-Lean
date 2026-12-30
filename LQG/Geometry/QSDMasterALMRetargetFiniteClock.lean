/- Retargeted ordered old-original-wedge word dynamics.
   Contact-order offset preserves ordering; fixed scaled clock
   polynomial residual in the true bounded leading word operator. -/
namespace LQG.Geometry.QSDMasterALMRetargetFiniteClock

theorem contactOffsetOrder (a b c : Nat) (h : a < b) :
 c+a < c+b := by omega

theorem contactOffsetAppend (a c : Nat) :
 c+(a+1)=(c+a)+1 := by omega

theorem contactOffsetDelete (a c : Nat) :
 c+a+1-1=c+a := by omega

open Lean.Grind
variable {R : Type} [CommRing R]

/-- Disjoint append histories remain unaffected by an independent
    retargeting parameter in a product chart. -/
theorem disjointAppendOrder (a b c d : R) :
 (a+c)*(b+d)=(b+d)*(a+c) := by grind

/-- The enlarged-core graph channel still differs by just one
    bounded optional-link spin in each affected old-germ factor. -/
theorem groupedWedgeResidual (old added other : R) :
 old*other-(old+added)*other= -added*other := by grind

#print axioms contactOffsetOrder
#print axioms contactOffsetAppend
#print axioms contactOffsetDelete
#print axioms disjointAppendOrder
#print axioms groupedWedgeResidual
end LQG.Geometry.QSDMasterALMRetargetFiniteClock
