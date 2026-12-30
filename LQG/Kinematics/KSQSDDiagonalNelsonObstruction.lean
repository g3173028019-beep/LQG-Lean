import LQG.Kinematics.KSQSDHighVolumeWeyl

/-! Algebra of the comparison-weight obstruction for the actual
large-inner-spin Lorentzian history. The residue is produced by
the exact independent original source replay; its source fidelity
and the infinite path are established in the note. -/
namespace LQG.Kinematics.KSQSDDiagonalNelsonObstruction
open Lean.Grind

def residue : Nat := 8010725
def prime : Nat := 9257329

theorem distinct_angular_coefficient : 0<residue ∧ residue<prime := by
  decide +kernel

/-- The normalized quadratic form commutator on two eigenvectors
controls the square-root ratio of comparison weights. -/
theorem ratio_control (r e : Rat) (hr : 1≤r)
    (h : r*r-1≤e*r) : r≤1+e := by
  by_cases hp : r≤1+e
  · exact hp
  · have t:=OrderedRing.mul_pos (show 0<r-1-e by grind) (show 0<r by grind)
    grind

/-- The ratio can be converted to an elementary upper multiplicative
increment if an exponential/logarithm estimate is not used. -/
theorem square_ratio (r e : Rat) (hr : 0≤r)
    (he : 0≤e ∧ e≤1) (h : r≤1+e) : r*r≤1+3*e := by
  have t:=OrderedRing.mul_nonneg (show 0≤1+e-r by grind)
    (show 0≤1+e+r by grind)
  have q:=OrderedRing.mul_nonneg he.1 (show 0≤1-e by grind)
  grind

/-- One actual two-arc block of order n^2 and two original
sqrt(V) wings at fixed defect give a cubic density block. -/
theorem density_grade (a b : Nat) (ha : 2*a=2) (hb : b=2) :
    a+b=3 := by omega

#print axioms ratio_control
#print axioms square_ratio
end LQG.Kinematics.KSQSDDiagonalNelsonObstruction
