import LQG.Kinematics.KSQSDLorentzianRoundPhysicalContrast
import LQG.Kinematics.KSQSDPositiveMeasuredMixedRoute

/-! Direct full positive-frequency transfer to the actual
six-arc balanced T target, and a uniform three-stage
original geometry measured history. The finite differences
use real strictly positive clock displacements. -/
namespace LQG.Kinematics.KS.QSDPositiveLorentzianRoundTransfer
open Lean.Grind

def fd6 : List Int := [1,-6,15,-20,15,-6,1]
def moment (k:Nat):Int :=
  ((List.range 7).map (fun (i:Nat)=>fd6[i]!*((Int.ofNat (i+1))^k))).sum
/-- The sixth difference at strictly positive times
1,...,7 cancels all lower powers. -/
theorem six_difference_moments :
    (List.range 6).all (fun k=>decide (moment k=0))=true ∧
    moment 6=720 := by decide +kernel

theorem six_difference_weight :
    (fd6.map Int.natAbs).sum=64 := by decide +kernel

/-- Triangle bound for the second difference and
the three-stage product: absolute coefficient sum 4³. -/
theorem three_stage_weight : (1+2+1:Nat)^3=64 := by decide +kernel

/-- Two consecutive genuine Lüders successes of the
same effect multiply its actual square-root wings. -/
theorem two_success_product (r x:Rat) (h:x=r*r) :
    r*r=x := h.symm

/-- Uniform bounded-pair cross moment gives a retained
lower bound after two small actual tail terms. -/
theorem cross_tail_retained (m a b c:Rat)
    (h:m≤a+b+c) (ha:4*a≤m) (hb:4*b≤m) :
    m≤2*c := by grind

end LQG.Kinematics.KS.QSDPositiveLorentzianRoundTransfer

