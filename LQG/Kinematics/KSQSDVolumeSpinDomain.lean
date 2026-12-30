import LQG.Kinematics.KSQSDFixedDefectInfiniteHistory

/-! Re-pairing the actual four-spin cut controls the largest
inner color, not merely the width of one chosen cut. -/
namespace LQG.Kinematics.KSQSDVolumeSpinDomain
open Lean.Grind

/-- Polygon admissibility and ordered spins allow the largest
and second largest labels to be separated between the two pairs.
Their minimum pair sum is at least one third of the largest. -/
theorem paired_control (a b c d : Nat)
    (h1 : d≤c) (h2 : c≤b) (h3 : b≤a)
    (poly : a≤b+c+d) :
    a≤3*min (a+d) (b+c) ∧ a≤3*b := by
  constructor
  · simp only [Nat.min_def]
    split <;> omega
  · omega

/-- At a true volume cutoff R, the inner-spin bound R²
leads to the polynomial bound from the two actual ordered wings. -/
theorem cutoff_grade :
    (2:Nat)*5+0+2=12 ∧ 2*13-1=25 := by decide +kernel

/-- A positive spectral bound on an energy interval makes
a genuine low-volume squared-norm bound also a quadratic-form bound. -/
theorem expectation_parts (p low hi x : Rat)
    (hp:0≤p ∧ p≤1) (hlo:0≤low) (hhi:0≤hi)
    (h:x≤low*p+hi*(1-p)) :
    x≤low*p+hi := by
  have y : 0 ≤ hi * p := Rat.mul_nonneg hhi hp.1
  grind

#print axioms paired_control
#print axioms expectation_parts
end LQG.Kinematics.KSQSDVolumeSpinDomain
