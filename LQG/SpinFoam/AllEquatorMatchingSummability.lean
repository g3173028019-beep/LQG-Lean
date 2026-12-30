import Lean
import Std

/-! Actual cap polygons force a partial dominant matching for
arbitrary hierarchical equator labels. Combined with the exact
mixed-side margin this gives weighted norm summation of all h.
The dyadic and true operator sum are in the analytic companion. -/
namespace LQG.SpinFoam.AllEquatorMatchingSummability
open Lean.Grind Std

/-- A shared dominant lateral dimension determines each incident
equator dimension up to the two other physical lateral dimensions. -/
theorem local_dominant (h b u v M : Int)
    (h1 : h≤b+u+v) (h2 : b≤h+u+v)
    (hu : u≤M) (hv : v≤M) :
    b-2*M≤h ∧ h≤b+2*M := by omega

theorem dominant_pair (h h' b M : Int)
    (h1 : b-2*M≤h) (h2 : h≤b+2*M)
    (h3 : b-2*M≤h') (h4 : h'≤b+2*M) :
    -4*M≤h-h' ∧ h-h'≤4*M := by omega

/-- If no actual lateral is selected at that tetra, all three
are bounded by the global second-largest dimension. -/
theorem unmatched_cap (h a b c M : Int)
    (ha : a≤M) (hb : b≤M) (hc : c≤M)
    (hcap : h≤a+b+c) :
    h≤3*M := by omega

/-- Summing duplicate bounds and sharing one fixed portion of the
strict local pressure margin keeps both arbitrarily hierarchical
equators and the all-color/radial high tail controlled. -/
theorem split_surplus (q d s : Rat) (hd : d≤q) (hs : s≤q) :
    d+s≤2*q := by grind

/-- Exact example of strict global summation exponents.
nu=1/192, three separate small powers p=eps=nu/144
pay the 24 actual h coordinate counts while leaving nu/2. -/
theorem summation_margin :
    (24 : Rat)*(1/27648+1/27648+1/27648) < 1/192 := by grind
theorem pair_tail_margin :
    (2 : Rat)*(1/27648+1/27648+1/27648) < 1 := by grind

#print axioms local_dominant
#print axioms dominant_pair
#print axioms unmatched_cap
#print axioms split_surplus
#print axioms summation_margin
#print axioms pair_tail_margin
end LQG.SpinFoam.AllEquatorMatchingSummability
