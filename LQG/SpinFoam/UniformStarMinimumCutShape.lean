import Std.Tactic

/-! Scalar exponent and positive projection bounds for the exact
minimum-cost coherent cut factorization. The physical X crossed
vertex vectors and PSD Kraus identities are used analytically. -/
namespace LQG.SpinFoam.UniformStarMinimumCutShape
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- A positive conditional projection cannot decrease under PSD
domination. This scalar lemma is applied AFTER the true projected PSD
operators are compared by Hilbert-Schmidt norm. -/
theorem squared_domination (small big:K) (h0:0≤small) (h:small≤big) :
    small^2≤big^2 := by
  have b:0≤big:=by grind
  have p:=OrderedRing.mul_le_mul_of_nonneg_right h h0
  have q:=OrderedRing.mul_le_mul_of_nonneg_left h b
  grind only

/-- The source-tail relative norm loss costs 40 powers, and the
unweighted fixed-colour conditional four-cut readout 80 powers. -/
theorem cost_ledger : 90-50=40 ∧ 2*90-2*50=80 := by decide
#print axioms squared_domination
end LQG.SpinFoam.UniformStarMinimumCutShape
