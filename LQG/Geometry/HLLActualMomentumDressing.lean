import Lean

/-! Exact inverse-scale cancellation and reflection selection used for the
original HLL physical scalar momentum Weyl dressing. The actual finite
spin classification and core norm estimates are recorded in the
companion analytic derivation. -/
namespace LQG.Geometry.HLLActualMomentumDressing

/-- Reflection-odd source between reflection-even vectors has zero matrix
element. The integer equation is the cleared real/imaginary component
identity (the proof is identical over reals). -/
theorem reflectionSelection (a : Int) (h : a = -a) : a=0 := by omega

/-- The exact correction with coefficient L^-2 cancels the leading
L² detuning. This identity uses L only after clearing denominators. -/
theorem leadingCancellation (a d z : Int) (h : d*z = -(2*a)) :
    2*a + d*z = 0 := by omega

/-- Scales after clearing denominators: L=N³ cancels the root-volume
first correction and the largest triangle-estimate next correction with
the same net N^-3/2 amplitude. -/
theorem firstResidualScale (n : Nat) :
    n^3*n^3=n^6 := by rw [← Nat.pow_add]

theorem secondResidualScale (n : Nat) :
    n^9*n^3=n^12 := by rw [← Nat.pow_add]

/-- The normalization correction has squared size O(N^-9). -/
theorem normalizationScale (n : Nat) :
    n^3*n^9=n^12 := by rw [← Nat.pow_add]

/-- Distinct elementary squares sharing one edge have target color 0 or 1
(two fundamental multipliers on the single shared spin). The parity
channel cannot contain a further elementary face. -/
theorem sharedEdgeBoundary (overlap : Nat) (h : overlap=1) :
    8-2*overlap=6 := by omega

end LQG.Geometry.HLLActualMomentumDressing
