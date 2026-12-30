import LQG.SpinFoam.ChargedPressureBoundaryGeometry

namespace LQG.SpinFoam.AllChargeCyclicPressure
open Lean.Grind Std

/-- Two genuine cap rank counts and their *one* shared charge count
on a matched side; unlike a naive three-fold max this bounds the
coordinates by three quarters of the sum of the four ordinary logs. -/
theorem coupled_cap_dimension (a b c d : Int) :
    4*(min a b + min c d + min (max a b) (max c d))
        ≤ 3*(a+b+c+d) := by omega

/-- Cleared mixed scale degree. If W is 48 times the negative box
degree before the nonnegative radial excess terms, keeping angle or
rerooting gives these two distinct lower bounds. The exact 5:1
convex combination pays one unit per total exterior log E. -/
theorem rank_summability_credit (E X W : Int)
    (hq : 6*E-24*X ≤ W) (hr : 120*X-24*E ≤ W) :
    E ≤ W := by omega

/-- After the input/output rank minimum, true rank log ≤5 E/4.
Sixty times the available degree therefore pays it. -/
theorem schatten_threshold (rankLog total degree : Int)
    (hr : 4*rankLog ≤ 5*total) (hg : total ≤ 48*degree) :
    rankLog ≤ 60*degree := by omega

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Rayleigh test of a compressed true eigenvector: the first-order
tail cancels. w is its missing squared probability and r the signed
quadratic form of the discarded part. -/
theorem squared_ritz_identity (p w r : K) :
    p*(1-w)-(p*(1-2*w)+r)=p*w-r := by grind

theorem squared_ritz_lower (p w r : K) (h : -(p*w)≤r) :
    p*(1-w)-(p*(1-2*w)+r) ≤ 2*(p*w) := by
  rw [squared_ritz_identity]
  grind

/-- The integer depth 62 is the first even one above the proven
all-charge Schatten threshold; no converse at 60 is asserted. -/
theorem first_guaranteed_even_trace :
    60 < 2*31 ∧ ∀ m : Nat, 60 < 2*m → 31 ≤ m := by
  constructor
  · decide
  · intro m hm
    omega

#print axioms coupled_cap_dimension
#print axioms rank_summability_credit
#print axioms schatten_threshold
#print axioms squared_ritz_lower
#print axioms first_guaranteed_even_trace
end LQG.SpinFoam.AllChargeCyclicPressure
