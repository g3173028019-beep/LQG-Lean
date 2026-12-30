import Std

/-! Finite measurement-error kernels used in the growing-time HLL
record. They do not assume commuting detectors at distinct dust times. -/
namespace LQG.Canonical.CubicDustGrowingClockRecord

def budget (e : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => budget e n+e n

/-- Consecutive isometries telescope in state norm; only their
single-step errors on the undisturbed comparison state are required. -/
theorem telescoping (d e : Nat → Rat)
    (h : ∀ n, d (n+1) ≤ d n+e n) (m : Nat) :
    d m ≤ d 0+budget e m := by
  induction m with
  | zero => simp [budget]; grind
  | succ m ih =>
    have hs := h m
    simp only [budget]
    grind

/-- Character reordering error and the bounded slow reference,
before Gronwall. This algebra does not multiply a large naked action
by a discrepancy of angle operators. -/
theorem productDeviation (y c i k : Rat) :
    y*i-c*k=y*(i-k)+(y-c)*k := by grind

/-- One instrument that decodes two different control words gives an
actual lower bound on the difference of their outcome probabilities. -/
theorem disjointRecord (p q η : Rat) (hp : 1-η≤p) (hq : q≤η) :
    1-2*η≤p-q := by grind

/-- Discrete finite-outcome Born gap kernel before Cauchy-Schwarz. -/
theorem realBornGap (p q : Rat) : p^2-q^2=(p-q)*(p+q) := by grind

#print axioms telescoping
#print axioms disjointRecord
end LQG.Canonical.CubicDustGrowingClockRecord
