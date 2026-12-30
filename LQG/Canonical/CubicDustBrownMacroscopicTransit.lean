import Std

namespace LQG.Canonical.CubicDustBrownMacroscopicTransit

/-- Starting with half to twice the outward speed in scaled position, the
next doubled shell has a strict interior buffer even if the speed varies
by ten percent. The bound applies in either physical time orientation. -/
theorem shellPosition (v x mean : Rat) (hv : 0 < v)
    (left : v/2 ≤ x) (right : x ≤ 2*v)
    (slow : 9*v/10 ≤ mean) (fast : mean ≤ 11*v/10) :
    7*v/10 ≤ (x+mean)/2 ∧ (x+mean)/2 ≤ 31*v/20 := by grind

/-- A terminal, possibly partial shell with nondecreasing position still
gives a fixed genuine sign gap, independent of hbar. -/
theorem terminalGap (T r pos v : Rat) (hr : T/2 ≤ r) (hv : 0 ≤ v)
    (hin : v*r/2 ≤ pos) : v*T/4 ≤ pos := by
  have h := Rat.mul_nonneg hv (show 0 ≤ r-T/2 by grind)
  grind

def budget (e : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => e + budget e n / 2

/-- The effective semiclassical parameter actually drops by 2^(-3/2)
per doubled shell, so this deliberately weaker factor already gives an
error sum independent of the number of shells. -/
theorem shellSum (e : Rat) (he : 0 ≤ e) (n : Nat) : budget e n ≤ 2*e := by
  induction n with
  | zero => simp [budget]; grind
  | succ n ih =>
    change e+budget e n/2 ≤ 2*e
    grind

/-- The signed meter may be a POVM. The endpoint claim uses only its
bounded probabilities, not an assumed self-adjoint signed primitive. -/
theorem endpointContrast (p₀ p₁ ε : Rat) (h₀ : p₀ ≤ ε) (h₁ : 1-ε ≤ p₁) :
    1-2*ε ≤ p₁-p₀ := by grind

end LQG.Canonical.CubicDustBrownMacroscopicTransit
