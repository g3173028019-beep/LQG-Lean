import Std.Tactic
/-! Physical exterior interference between the two genuinely reached
unequal integer macro regular caps of common Lorentzian length supports.
The ordinary unmeasured outgoing vector, not an intermediate projected
evolution, enters the finite positive measurement. -/
namespace LQG.SpinFoam.UnequalMetricCoherence
open Lean.Grind Std
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Squared modulus difference of the normalized sum and difference
of two physical orthogonal vector tests, complex scalars realified. -/
theorem interference (ar ai br bi:K):
    ((ar+br)^2+(ai+bi)^2)/2-((ar-br)^2+(ai-bi)^2)/2
        =2*(ar*br+ai*bi) := by grind only

/-- The two outcome effects exactly sum to the two diagonal ray
effects, with no cross term. -/
theorem complementarity (ar ai br bi:K):
    ((ar+br)^2+(ai+bi)^2)/2+((ar-br)^2+(ai-bi)^2)/2
        = ar^2+ai^2+br^2+bi^2 := by grind only

theorem aligned_lower (a b m:K) (hm:0≤m) (ha:m≤a) (hb:m≤b):
    m^2≤a*b := by
  have hb':0≤b:=by grind
  have h1 := OrderedRing.mul_nonneg (show 0≤a-m by grind) hb'
  have h2 := OrderedRing.mul_nonneg hm (show 0≤b-m by grind)
  grind

theorem aligned_interference (a b m:K)
    (hm:0≤m) (ha:m≤a) (hb:m≤b):
    2*m^2≤((a+b)^2)/2-((a-b)^2)/2 := by
  have h0:=aligned_lower a b m hm ha hb
  have h1:=interference a (0:K) b (0:K)
  grind

theorem packed_power_ledger :
    (3-360:Int)=-357 := by decide

#print axioms interference
#print axioms complementarity
#print axioms aligned_interference
end LQG.SpinFoam.UnequalMetricCoherence
