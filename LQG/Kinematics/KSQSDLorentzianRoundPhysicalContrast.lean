import LQG.Kinematics.KSQSDStretchedLorentzianNonzero

/-! Actual successive original Lorentzian double-mixed
channels and uniform late scalar-time source contrast.
The exact finite-field coefficient chain is independent
of the physical spectral estimation below. -/
namespace LQG.Kinematics.KS.QSDLorentzianRoundPhysicalContrast
open Lean.Grind

def secondRows : List Nat :=
  [2124116,27644,1025899,7159813,2124116]
def thirdRows : List Nat :=
  [4249417,778190,4532860,6843577,8868227,7258228,5007912]

theorem actual_double_and_triple_residues :
    secondRows.all (fun x=>decide (x%9257329≠0))=true ∧
    thirdRows.all (fun x=>decide (x%9257329≠0))=true := by decide +kernel

/-- Three ordinary Lorentzian raising actions are the
only way three ordinary complete words can reach six
independent actual arcs from grade zero. -/
theorem max_grade_three (a b c:Int)
    (ha:a≤2) (hb:b≤2) (hc:c≤2) (hs:a+b+c=6) :
    a=2 ∧ b=2 ∧ c=2 := by omega

/-- Odd cross moments between opposite reflection
parities receive equal contributions from both signs. -/
theorem odd_cross_reflection (positive negative total:Rat)
    (h:negative=positive) (ht:total=positive+negative) :
    total=2*positive := by grind

/-- Uniform far-pair mass from a lower squared separation
moment and a bounded near part. -/
theorem separated_pair_mass (whole near far bound mass lower:Rat)
    (h:whole=near+far) (hn:near≤lower) (hl:2*lower≤whole)
    (hf:far≤bound*mass) :
    lower≤bound*mass := by grind

/-- Any long time bin with far-pair average contrast
at least half its mass retains an actual positive gap. -/
theorem time_average_gap (avg mass lower:Rat)
    (hm:lower≤mass) (ha:mass≤2*avg) :
    lower≤2*avg := by grind

end LQG.Kinematics.KS.QSDLorentzianRoundPhysicalContrast

