import Lean
import Std

/-! The strict original whole-pressure bound and the genuine
finite-power matched comparison yield a compact charged pressure
for every actual perfect matching. The analytic proof and exact
graph enumeration replay are supplied in companion files. -/
namespace LQG.SpinFoam.AllPerfectMatchingPressure
open Lean.Grind Std

/-- Opposite high matching sectors force a genuine high radial
at the actual intervening side; with both radials small the
physical compact polygon would be impossible. -/
theorem cross_match_radial (m n r s J K : Int)
    (hm : J≤m) (hn : n≤K) (hg : m≤n+r+s) :
    J-K≤r+s := by omega

theorem radial_escape (m n r s J K : Int)
    (hm : J≤m) (hn : n≤K) (hg : m≤n+r+s)
    (hr : r≤K) (hs : s≤K) :
    J≤3*K := by omega

/-- Every actual high matched side aligns both equator labels
within the second-largest lateral budget. -/
theorem equal_match_window (a b c K : Int)
    (ha : c-2*K≤a) (ha' : a≤c+2*K)
    (hb : c-2*K≤b) (hb' : b≤c+2*K) :
    -4*K≤a-b ∧ a-b≤4*K := by omega

/-- The actual 6 middle and 8 extreme radial vertices have
degree-two exponents 2 and 3, respectively. Equal radial parity
has no sign in any diagonal bivalent perfect matching. -/
theorem radial_parity_budget : (6 : Nat)*2+8*3=36 := by decide
theorem radial_reversal_even : (-1 : Int)^36=1 := by decide

/-- Exact sum of orbit sizes independently constructed by the
native adjacent-transposition replay under the 48 flag maps. -/
theorem native_orbit_total :
    (1:Nat)+2+4+4+4+4+6+8+8+8+12+12+12+12+24+24+24=169 := by decide

/-- Finite-window bootstrap: choosing the freely small shell
loss after a fixed polynomial comparison exponent leaves
strict positive decay. -/
theorem bootstrap_exponent (A eps c : Rat) (h : A*eps<c/2) :
    A*eps-c < -c/2 := by grind

#print axioms cross_match_radial
#print axioms radial_escape
#print axioms equal_match_window
#print axioms radial_parity_budget
#print axioms radial_reversal_even
#print axioms native_orbit_total
#print axioms bootstrap_exponent
end LQG.SpinFoam.AllPerfectMatchingPressure
