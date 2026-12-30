import Lean
import Std

/-! Charged unequal equator references: the actual two endpoint
Gauss bounds and common physical seam label determine the
bounded mismatch sectors. Analytic compact operator proof is
recorded in the companion note. -/
namespace LQG.SpinFoam.AllChargedMatchingPressure
open Lean.Grind Std

/-- The same shared matched side has charges sig and sig-delta
relative to the two actual high references. Doubled spin units. -/
theorem opposite_endpoint (a b h d sig : Int)
    (hb : b=a+sig) (hh : h=a+d) : b-h=sig-d := by omega

theorem charge_window (sig d K : Int)
    (h1 : -2*K≤sig) (h2 : sig≤2*K)
    (h3 : -2*K≤sig-d) (h4 : sig-d≤2*K) :
    -4*K≤d ∧ d≤4*K := by omega

/-- Two true ordinary high colors on a common seam cannot be
made equal by distinct unbounded offsets. -/
theorem seam_charge (a b x y c : Int)
    (hx : c=a+x) (hy : c=b+y) : x-y=b-a := by omega

theorem seam_mismatch_bound (a b x y c K : Int)
    (hx : c=a+x) (hy : c=b+y)
    (h1 : -K≤x) (h2 : x≤K) (h3 : -K≤y) (h4 : y≤K) :
    -2*K≤b-a ∧ b-a≤2*K := by omega

/-- Interior gauge labels changing their high references do not
create an independent side count: their common label difference
is forced exactly by the two local charges. -/
theorem common_tag_charge (a b u v s t s' t' : Int)
    (hu : u=a+s) (hv : v=a+t)
    (hu' : u=b+s') (hv' : v=b+t') :
    s-t=s'-t' := by omega

#print axioms opposite_endpoint
#print axioms charge_window
#print axioms seam_charge
#print axioms seam_mismatch_bound
#print axioms common_tag_charge
end LQG.SpinFoam.AllChargedMatchingPressure
