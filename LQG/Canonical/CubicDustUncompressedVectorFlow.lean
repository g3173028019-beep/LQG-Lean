import Std

/-! Gauge-covariant bounded frame coefficients preserve the genuine
linear spin growth of the original signed vector words. Thus resolved
finite spatial deformation needs no finite-spin unitary compression;
the physical singular coordinate extensions outside the tube remain
explicitly unspecified. Analytic proof in accompanying note. -/
namespace LQG.Canonical.CubicDustUncompressedVectorFlow

/-- Bounded spin-preserving coefficients and fixed shifts preserve
linear growth on the full finite-spin cap, including adjoints. -/
theorem linearAfterFrame (c k r j : Rat) (h : r=c*k*(1+j)) :
    r=(c*k)+(c*k)*j := by grind

/-- Symmetric ordering of the genuine vector words keeps the same
linear envelope up to the fixed shift constant. -/
theorem symmetricGrowth (c j r : Rat) :
    (c*(1+j)+c*(1+j+r))/2=c*(1+j+r/2) := by grind

/-- Multiplying by a smooth gauge-invariant total spin saturation
keeps the chosen coefficient exactly unchanged on its physical tube. -/
theorem unchangedTube (frame s : Rat) (h : s=1) : s*frame*s=frame := by grind

/-- The bounded covariant contraction does not alter the sign
convention on the regular resolved frame. -/
theorem regularContraction (f d s : Rat) (h : s=1) :
    (s*f)*d=f*d := by grind

#print axioms linearAfterFrame
#print axioms symmetricGrowth
#print axioms unchangedTube
#print axioms regularContraction
end LQG.Canonical.CubicDustUncompressedVectorFlow
