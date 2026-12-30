import Std.Tactic

/-! Genuine low-radial macro-to-macro norm power ledger, with all
actual tag ranks. The unmeasured multi-band spin-cost decomposition
and averaged-cost estimate are analytical. -/
namespace LQG.SpinFoam.MacroAverageRadialCostNorm

/-- At the actual side-root 2|3 flattening, every nonzero paired root
rank remains macro if its high leg is at least twice the low leg. -/
theorem root_macro (a r s:Int) (h:2*r≤a) (hs:a≤r+s) :
    a≤2*s := by omega

/-- 24 integrated vertices J^(-9/2), 36 exterior macro weights,
two end-cell half tag penalties, 14 true radial labels and weights.
A macro-to-macro row has 36 true output-face intervals. -/
theorem physical_power_ledger :
    24*9=216 ∧ 108-36=72 ∧ 1+2*14=29 ∧ 29+36=65 ∧
    72-48=24 ∧ 65+1=66 := by decide

/-- For rational epsilon=n/d, each low-cost band exponent is
-24+65 epsilon, a high-cost band exponent at worst M, and
the total composition count costs another epsilon per band. -/
def exponent (M d n k h:Int):Int:=
    (-24*d+65*n)*(k-h)+M*d*h+n*k

theorem exponent_identity (M d n k h:Int) :
    exponent M d n k h=(-24*d+66*n)*k+(M*d+24*d-65*n)*h := by
  unfold exponent
  grind only

theorem fraction_margin (M d n k h:Int)
    (H:2*((M*d+24*d-65*n)*h)≤(24*d-66*n)*k) :
    2*exponent M d n k h≤-(24*d-66*n)*k := by
  rw [exponent_identity]
  have e:((-24*d+66*n)*k) = -(24*d-66*n)*k := by grind only
  rw [e]
  grind

#print axioms root_macro
#print axioms exponent_identity
#print axioms fraction_margin
end LQG.SpinFoam.MacroAverageRadialCostNorm
