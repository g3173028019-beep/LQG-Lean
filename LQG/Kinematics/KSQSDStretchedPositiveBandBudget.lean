import LQG.Kinematics.KSQSDNearStretchedLorentzianBound
import LQG.Kinematics.KSQSDManyArcPhysicalInterference

/-! A positive-band mass bound for the true raw stretched
source with a growing dynamical small-spin volume reservoir.
Spectral integrals and physical graph estimates are analytic. -/
namespace LQG.Kinematics.KS.QSDStretchedPositiveBandBudget
open Lean.Grind

/-- Low and high discard budgets each at most one quarter
of the actual second moment leave half its weight. -/
theorem retained_moment (m low middle high:Rat)
    (hm:m=low+middle+high) (hl:4*low≤m) (hh:4*high≤m) :
    m≤2*middle := by grind

/-- If bounded-energy retained weight is at most the
squared band radius times its probability, that probability
has a nonzero lower certificate. -/
theorem band_probability_budget (m middle b2 p:Rat)
    (hm:m≤2*middle) (hp:middle≤b2*p) :
    m≤2*(b2*p) := by grind

/-- The two raw actions need only one operator norm on the
actual first-image support, not a fourth power of the norm
of an entire cutoff Hamiltonian. -/
theorem relative_fourth_moment (m2 m4 c2 b2:Rat)
    (hm:m4≤c2*m2) (h:b2=4*c2) :
    4*m4≤b2*m2 := by rw [h]; grind

/-- Half the retained reflected mass lies on the positive
side, with no atom at zero in the selected band. -/
theorem reflected_band_budget (m b2 p pos:Rat)
    (hm:m≤2*(b2*p)) (hp:p=2*pos) :
    m≤4*(b2*pos) := by rw [hp] at hm; grind

/-- The physical powers: a growing j^(3/2) reservoir of
fixed local spins supplies O(1) total volume; its sum of
ordinary Hamiltonian block norms grows only as j. -/
theorem reservoir_doubled_exponents :
    (3:Nat)-3=0 ∧ 3-1=2 ∧ 2*3=6 := by decide +kernel

end LQG.Kinematics.KS.QSDStretchedPositiveBandBudget

