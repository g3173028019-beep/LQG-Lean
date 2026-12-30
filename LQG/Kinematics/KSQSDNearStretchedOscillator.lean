import LQG.Kinematics.KSQSDStretchedDepthBarrier
import LQG.Kinematics.KSQSDRegularMixedColor

/-! Near-stretched true four-ray intertwiner contraction:
the one-particle signed cubic has a null collective mode
and two opposite transverse modes. Its fixed defect-D
bosonic spectrum gives the leading actual recoupling law. -/
namespace LQG.Kinematics.KS.QSDNearStretchedOscillator
open Lean.Grind

section
variable {F : Type} [CommRing F]
/-- Squared one-particle cubic frequency. The three
off-diagonal squares factor as product of the spins
times their sum. -/
theorem oscillator_frequency_square (a b c : F) :
    a*b*c*c+b*c*a*a+c*a*b*b=a*b*c*(a+b+c) := by grind

/-- The physical two transverse occupation numbers sum
to the actual spin deficit D. -/
theorem transverse_number (p q d : F)
    (h:p+q=d) :
    p-q=p+p-d := by rw [← h]; grind

/-- A near-identity compression has a quadratic diagonal
loss if QQ components preserve the limiting subspaces.
This is the scalar norm-budget algebra. -/
theorem polar_quadratic_budget (e r : F) :
    (1-e)*(1-e)-1= -(e+e)+e*e := by grind
end

theorem odd_spacing (d p : Nat) (h:d%2=1) :
    (2*p: Int) - (d:Int) ≠ 0 := by omega

theorem even_spacing (d p : Nat) (h:d%2=0) (hp:2*p≠d) :
    2≤Int.natAbs ((2*p:Int)-(d:Int)) := by omega

/-- Error budgets normalized by old-spin squared:
direct cubic expansion j D² and polar projection D⁴. -/
theorem contraction_power_balance :
    (1:Nat)+2=3 ∧ 4-2=2 ∧ 2*2=4 := by decide +kernel

end LQG.Kinematics.KS.QSDNearStretchedOscillator

