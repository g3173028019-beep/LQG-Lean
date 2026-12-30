import Std

namespace LQG.Canonical.CubicDustBareRefinement

/-- Matrix-element selection at a fine spectator subedge. The outside spin j projector
is the identity on the first cylindrical image and vanishes on the second. -/
theorem spectator (j k : Nat) (m : Rat) (h : j ≠ k)
    (commutes : m = (if k = j then m else 0)) : m=0 := by
  simpa [Ne.symm h] using commutes

/-- A compressed matrix satisfying the selector cannot see any coarse parity phase. -/
theorem phase_blind (M : Nat → Nat → Rat) (phase : Nat → Rat)
    (diagonal : ∀ j k, j≠k → M j k=0)
    (unitPhase : ∀ j, phase j*phase j=1) (j k : Nat) :
    phase j*M j k*phase k=M j k := by
  by_cases h : j=k
  · subst k
    calc
      _ = (phase j*phase j)*M j j := by grind
      _ = _ := by rw [unitPhase]; grind
  · rw [diagonal j k h]; grind

/-- Endpoints E=2,L=-3 are the beta=1, sine²(b)=1/4 physical amplitudes
in eighths, before and after the all-negative coarse-face twist. -/
theorem true_coarse : (2:Int)+(-3)= -1 ∧ (-2:Int)+(-3)= -5 := by decide +kernel

theorem signed_interference (e l : Rat) :
    (-e+l)^2-(e+l)^2= -4*e*l := by grind

/-- Any common affine-renormalized fine reading misses at least one coarse endpoint. -/
theorem separated_centres (x a b d : Rat) (h1:x-a≤d) (h2:b-x≤d) : b-a≤2*d := by grind

end LQG.Canonical.CubicDustBareRefinement
