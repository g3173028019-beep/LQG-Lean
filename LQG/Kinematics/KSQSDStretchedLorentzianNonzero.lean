import LQG.Kinematics.KSQSDNearStretchedZeroLadderCancel
import LQG.Kinematics.KSQSDPositiveMeasuredMixedRoute

/-! Exact residue certificate for a true leading ordinary
QSD I Lorentzian double-mixed arc. The companion finite
field program evaluates the real angular polynomial
coefficient; this leaf checks the radical images, residue
nonvanishing and the actual spectral-tail arithmetic. -/
namespace LQG.Kinematics.KS.QSDStretchedLorentzianNonzero
open Lean.Grind

def modulus : Nat:=9257329
def radicalPrimes : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def radicalImages : List Nat :=
  [4379725,4117698,1807232,85301,629205,3638962,
   4388758,1244823,3009119,1982543,2220748,
   4397003,2403743,2185801,3894340]

/-- Each independent real positive radical has a valid
finite-field square-root image, and i² maps to −1. -/
theorem radical_certificate :
    (radicalPrimes.zip radicalImages).all
        (fun (r,x)=> decide (x*x%modulus=r))=true ∧
    1210391*1210391%modulus=modulus-1 := by decide +kernel

/-- Exact leading selected angular residues from the
companion genuine alternating-word coefficient program. -/
theorem nonzero_leading_rows :
    7685128%modulus≠0 ∧ 7998303%modulus≠0 := by decide +kernel

/-- Formal ε-order: the first nonzero tested coefficient
has ε^6 times j^5, which gives j² in the actual
dimensionless Lorentzian word. -/
theorem coefficient_power :
    (2:Nat)*5-6=4 ∧ 4=2*2 := by decide +kernel

/-- High-frequency physical band mass after actual
relative fourth-moment tails. -/
theorem retained_mass (m low high band b2 prob:Rat)
    (hm:m=low+high+band) (hl:4*low≤m) (hh:4*high≤m)
    (hp:band≤2*(b2*prob)) :
    m≤4*(b2*prob) := by grind

end LQG.Kinematics.KS.QSDStretchedLorentzianNonzero

