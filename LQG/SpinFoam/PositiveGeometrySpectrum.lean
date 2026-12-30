import Std.Tactic

/-! Scalar nuclei of polynomial positive self-spectrum support and the
endpoint-Chebyshev cross-support improvement for the actual full
unmeasured reflected EPRL transfer. -/
namespace LQG.SpinFoam.PositiveGeometrySpectrum
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- A nonnegative signed cubic moment forces at least half of the
absolute cubic moment to occur at positive eigenvalues. -/
theorem positive_cubic_mass (p n r : K)
    (hodd : n ≤ p) (ht : r^3 ≤ p+n) :
    r^3/2 ≤ p := by grind

/-- If the low positive window contributes at most r^3/8,
the true high-window projection retains polynomial mass. -/
theorem positive_window_mass (p low mass r : K)
    (hp : r^3/2 ≤ p) (hl : low ≤ r^3/8)
    (hm : p-low ≤ mass) :
    3*r^3/8 ≤ mass := by grind

/-- Analytic Chebyshev differential recurrence about x=1 has
nonnegative numerator whenever 0<=k<=n and the preceding coefficient
is nonnegative. -/
theorem chebyshev_recurrence_sign (n k a : K)
    (hk : 0 ≤ k) (hn : k ≤ n) (ha : 0 ≤ a) :
    0 ≤ (n^2-k^2)*a := by
  have h1 : 0 ≤ n-k := by grind
  have h2 : 0 ≤ n+k := by grind
  have h3 := OrderedRing.mul_nonneg h1 h2
  have h4 := OrderedRing.mul_nonneg h3 ha
  have eq : (n-k)*(n+k)*a = (n^2-k^2)*a := by grind only
  rw [eq] at h4
  exact h4

/-- The endpoint polynomial amplifies the true first-depth response
while keeping the entire low/negative spectrum bounded. -/
theorem cross_window_weight (total low high B mass : K)
    (hT : 8 ≤ total) (hL : low ≤ 3) (hs : total = low+high)
    (hU : high ≤ B*mass) :
    5 ≤ B*mass := by grind

#print axioms positive_window_mass
#print axioms chebyshev_recurrence_sign
end LQG.SpinFoam.PositiveGeometrySpectrum
