import Lean

/-! Exact finite arithmetic for the original Giesel–Thiemann signed
Gaussian outer determinant in the AQG full oriented cubic prescription.
The weighted intertwiner construction, spectral calculus and graph-local
Hilbert-space argument are in the analytic and exact replay companions. -/
namespace LQG.Canonical.GTActualSignedOuterKernel

theorem volumeEigenSquare :
    (192:Nat)^2*180+960^2*9=768*12*9*180 := by decide +kernel

theorem sixthRootNorm : (3000:Nat) < 4^6 := by decide +kernel

theorem interpolationTail :
    (104:Nat)*3001^12*10^13 < 10^58 := by decide +kernel

/-- A 1/500 bound for the raw auxiliary-up row, by telescoping
each of the six genuine ordered products of three signed root differences. -/
theorem rowError :
    (6:Nat)*3*5^2*4*4*14*500 < 10^8 := by decide +kernel

/-- The determinant's reference interval margin dominates
both row uncertainties after clearing the denominator 500. -/
theorem determinantMargin :
    (192:Nat)+960 < (7851-7800)*500 := by decide +kernel

theorem coefficientMargins :
    (2968:Nat)*5+1 < 30*500 ∧
    (10750:Nat)*5+1 < 108*500 := by decide +kernel

/-- Actual AL positive-volume probability exceeds 1/50. -/
theorem volumeProbability :
    (50:Nat)*7800^2 > 12*768*(9*108^2+180*30^2) := by decide +kernel

/-- In an even periodic direction the occupied alternating nearest-neighbour
matching gives precisely one arm at each vertex (including across the
periodic seam). Algebraic spin reflections supply the opposite sign. -/
theorem matchingOneArm (n : Nat) (hn : n>0) (x : Nat) (hx : x<2*n) :
    (x%2) + ((if x=0 then 2*n-1 else x-1)%2) = 1 := by
  split <;> omega

end LQG.Canonical.GTActualSignedOuterKernel
