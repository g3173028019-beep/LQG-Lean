import Std
/-! The physically correct GR and paired-wall exponents for the
separator yield an optimizable moment cost. Clear denominators to
avoid choices at the tied nonzero oscillatory tails. The original
coefficient asymptotics are analyzed separately. -/
namespace LQG.Phenomenology.TRSeparatorVolumeCost
open Std Lean.Grind
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- p is a simultaneous upper bound attainable as a threshold, not
an assertion of moment convergence at equality. -/
theorem fixed_extension_optimal (a b t:R)(gr:t≤2*b)(wall:t≤a-b-1):
    3*t≤2*(a-1) :=by grind

theorem unique_tie (a b t:R)(gr:t≤2*b)(wall:t≤a-b-1)
    (best:3*t=2*(a-1)):
    3*b=a-1 ∧ t=2*b ∧ t=a-b-1 :=by constructor <;> grind

theorem universal_ceiling (a b t:R)(high:a≤2)(gr:t≤2*b)(wall:t≤a-b-1):
    3*t≤2 ∧ (3*t=2→a=2 ∧ 3*b=1):=by
  constructor
  · grind
  · intro h
    constructor <;> grind

/-- Exponent conversion for the actual normalized original tape:
volume p times |v_n|² is comparable at the diagonal GR/wall tie to n^-1. -/
theorem tail_conversion (b d p₂ p₀:R)(G:p₀=2*b)(W:p₂=2*d-1):
    p₀-(1+2*b)= -1 ∧ p₂-2*d= -1:=by constructor <;> grind
end LQG.Phenomenology.TRSeparatorVolumeCost
#print axioms LQG.Phenomenology.TRSeparatorVolumeCost.unique_tie
#print axioms LQG.Phenomenology.TRSeparatorVolumeCost.universal_ceiling
