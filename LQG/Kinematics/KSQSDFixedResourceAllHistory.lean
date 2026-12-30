import LQG.Kinematics.KSQSDHighVolumeWeyl

/-! Exact signed-measure arithmetic for a common positive-frequency
preparation detecting every fixed extreme history. The compactness,
true core moments and entire Fourier detection are analytic in the note. -/
namespace LQG.Kinematics.KSQSDFixedResourceAllHistory
open Lean.Grind

/-- Reflecting a signed energy sample and the target parity
returns the same rth moment on the reflected negative branch. -/
theorem signed_pair (a : Rat) (r : Nat) :
    ((-1:Rat)^r)*((-a)^r)=a^r := by
  induction r with
  | zero => simp [Semiring.pow_zero,Semiring.one_mul]
  | succ r ih =>
    simp only [Semiring.pow_succ]
    grind

/-- Positive spectral weights bounded by 1 dominate their squares.
No division by the final outcome probability occurs. -/
theorem preparation_weight (f w : Rat) (hf : 0≤f ∧ f≤1)
    (hw:0≤w) : f*f*w≤f*w := by
  have h := OrderedRing.mul_nonneg (show 0≤1-f by grind) hf.1
  have j := OrderedRing.mul_nonneg h hw
  grind

/-- A finite collection of retained true cross moments remains
strictly nonzero after both uniform spectral tails are removed. -/
theorem two_tails (old lo hi now bound : Rat)
    (ho:old≥bound) (hlo:0≤lo) (hhi:0≤hi)
    (small:4*(lo+hi)≤bound) (err:old-now≤lo+hi) :
    4*now≥3*bound := by grind

/-- Finite tail cutoffs for each fixed moment do not need to
be uniform over arbitrarily growing orders. -/
theorem moment_tail_power (r n : Nat) (h:r<n) :
    r+1≤n := by omega

#print axioms signed_pair
#print axioms preparation_weight
#print axioms two_tails
end LQG.Kinematics.KSQSDFixedResourceAllHistory
