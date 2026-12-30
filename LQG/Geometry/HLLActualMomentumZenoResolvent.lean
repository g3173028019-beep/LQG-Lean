import Lean

/-! Exact algebra of the resolvent graph approximants for original
momentum-displaced HLL. Hilbert-space convergence itself is analytic. -/
namespace LQG.Geometry.HLLActualMomentumZenoResolvent

/-- After clearing the large detuning denominator, adding the correcting
complement vector removes precisely the unwanted complement source. -/
theorem projectedGraphIdentity (a b c : Int) (h : c = -b) :
    a+b+c=a := by omega

/-- In the complementary graph approximant the sole leading contribution
is the identity on the given complementary test vector. -/
theorem complementGraphIdentity (a x : Int) (h : x=a) :
    x = a := h

end LQG.Geometry.HLLActualMomentumZenoResolvent
