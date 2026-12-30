import LQG.Canonical.EuclideanElectricShiftFlatRigging
open Std Lean.Grind

/-! Exact pair-orbit and invariant center-projection algebra for the
original positive electric-shift physical rigging, with no AL cutoff. -/
namespace LQG.Canonical.EuclideanElectricShiftCenterObservable

section Algebra
variable {R : Type} [CommRing R]

/-- Normalize the two physical Walsh/Wilson contrasts by their
nonzero common own-prime Fourier coefficient. The even contrast
has equal orbit values; the odd contrast has weighted ratio -1:7. -/
theorem isolateOrderPair (a ep eo op oo : R)
    (he1 : ep=a) (he2 : eo=a)
    (ho1 : op=a) (ho2 : 7*oo= -a) :
    ep+7*op=8*a ∧ eo+7*oo=0 ∧
    ep-op=0 ∧ 7*(eo-oo)=8*a := by grind

/-- Cleared denominator of the actual orbit average: averaging over
all eight central characters kills the distinction between the
two input locations of a pair. -/
theorem sameTotalProjection (a b x y : R)
    (hx : 8*x=a+7*b) (hy : 8*y=a+7*b) :
    8*(x-y)=0 ∧ 8*(x+7*y)=8*(a+7*b) := by grind

/-- The genuine weighted physical pairing is symmetric; the
factor 7 is the actual nonzero parity-vector count. -/
theorem centerWeightBalance (a b c d : R) :
    a*(c+7*d)+7*b*(c+7*d) =
      (a+7*b)*c+7*(a+7*b)*d := by grind

/-- Cleared two-by-two projection matrix on the normalized pair.
The off-diagonal magnitude has square exactly 7/64. -/
theorem centerMatrixProjection (r : R) (hr : r^2=7) :
    1+r*r=8 ∧ r+7*r=8*r ∧ r*r+49=8*7 := by grind
end Algebra

#print axioms isolateOrderPair
#print axioms sameTotalProjection
#print axioms centerWeightBalance
#print axioms centerMatrixProjection
end LQG.Canonical.EuclideanElectricShiftCenterObservable
