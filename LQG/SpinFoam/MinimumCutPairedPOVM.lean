import Std.Tactic

/-! Physical opposite-pair coherent frame eigenvalues decrease in
the genuine compact pair spin. The continuous gauge-invariant POVM
and original uncut-symbol convergence are analytical. -/
namespace LQG.SpinFoam.MinimumCutPairedPOVM
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- t_{j,l+1}²/t_{j,l}²=(2j-l)/(2j+l+2). -/
theorem ratio_bounds (j l q:K) (hj:0≤j) (hl:0≤l)
    (hL:l≤2*j) (hq:q*(2*j+l+2)=2*j-l) :
    0≤q ∧ q≤1 := by
  have den:0<2*j+l+2:=by grind
  constructor
  · by_cases h:0≤q
    · exact h
    · have v:=OrderedRing.mul_pos (show 0< -q by grind) den
      grind only
  · by_cases h:q≤1
    · exact h
    · have v:=OrderedRing.mul_lt_mul_of_pos_right (show 1<q by grind) den
      grind only

theorem ratio_gap (j l q:K) (h:q*(2*j+l+2)=2*j-l):
    (1-q)*(2*j+l+2)=2*l+2 := by grind only

/-- If both normalized one-loop frame eigenvalues are <=1, their
product defines a positive success effect with positive complement. -/
theorem product_effect (a b:K) (ha:0≤a) (hA:a≤1) (hb:0≤b) (hB:b≤1):
    0≤a*b ∧ a*b≤1 := by
  constructor
  · exact OrderedRing.mul_nonneg ha hb
  · have q:=OrderedRing.mul_le_mul_of_nonneg_right hA hb
    grind only

#print axioms ratio_bounds
#print axioms ratio_gap
#print axioms product_effect
end LQG.SpinFoam.MinimumCutPairedPOVM
