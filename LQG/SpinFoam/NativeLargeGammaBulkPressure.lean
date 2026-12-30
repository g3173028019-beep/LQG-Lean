import Lean
import Std

/-! Elementary phase and polymer-ratio arithmetic for the
large real Immirzi vacuum phase of the true native EPRL box.
The uniform analytic integral bounds and exact physical graph
factorization are supplied in the accompanying note. -/
namespace LQG.SpinFoam.NativeLargeGammaBulkPressure
open Lean.Grind Std

/-- The actual Cartan phase uses a ratio of two opposite
linear norms. Its strict monotonicity follows by this numerator
identity when A=e^r>B=e^(-r), t2>t1. -/
theorem cartan_ratio_numerator (A B t1 t2 : Int) :
    (A+B*t1)*(B+A*t2)-(A+B*t2)*(B+A*t1)
      = (A*A-B*B)*(t2-t1) := by grind

/-- Real partition-function ratios in the indicated disk
are strictly positive; this is the induction's nonzero guard. -/
theorem positive_ratio (z u : Rat)
    (hu : 2*u≤1/2) (hz : 1-2*u≤z) :
    0<z := by grind

/-- Uniform geometric-sum denominator in the connected
defect-set recursion remains at least one half. -/
theorem polymer_margin (D u : Rat) (hu : D*D*u≤1/2) :
    1/2≤1-D*D*u := by grind

/-- Native primitive-neighbor graph degree bound (touching
at least one corner is a conservative adjacency choice). -/
theorem neighbor_count : (3:Nat)^4-1=80 := by decide

#print axioms cartan_ratio_numerator
#print axioms positive_ratio
#print axioms polymer_margin
#print axioms neighbor_count
end LQG.SpinFoam.NativeLargeGammaBulkPressure
