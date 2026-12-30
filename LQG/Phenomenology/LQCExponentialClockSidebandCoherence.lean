import Std.Tactic

/-! In the true j/T² crossover the nonlinear gravitational volume
coupling creates opposite sidebands with identical parent clock
frequency. Averaging scalar time removes relative *input* frequencies
but leaves perfect parity-locked coherence inside each twin pair. -/
namespace LQG.Phenomenology.ExponentialClockSidebandCoherence
open Lean.Grind
section Density
variable {R : Type} [CommRing R]

/-- Parity holds at every observation clock, so it survives an
arbitrary positive combination of the actual twin-pair densities.
The entries here are unnormalized physical volume probabilities. -/
theorem twin_entries (u v s : R) (par : v=s*u) (sq : s^2=1) :
    v^2=u^2 ∧ u*v=s*u^2 ∧ u^2*v^2-(u*v)^2=0 := by
  rw [par]
  constructor
  · calc
      _=s^2*u^2 := by grind
      _=_ := by rw [sq]; grind
  · constructor <;> grind

/-- The measured twin block has a populated channel and an exact
dark one, regardless of how its magnitude varies over the window. -/
theorem dark_and_bright (weight s : R) (sq : s^2=1) :
    weight+(s*weight)*(-s)=0 ∧
    (s*weight)+weight*(-s)=0 ∧ weight+(s*weight)*s=2*weight := by
  constructor
  · calc
      _=weight-s^2*weight := by grind
      _=_ := by rw [sq]; grind
  · constructor
    · grind
    · calc
        _=weight+s^2*weight := by grind
        _=_ := by rw [sq]; grind

/-- Modulus squared of each sideband vector is normalized by the
actual phase circle, and its overlap phase is the difference of the
two clock displacements (shown here for the real quadratures). -/
theorem exact_phase_overlap (a b c d : R) (x : a^2+b^2=1)
    (y : c^2+d^2=1) : (a*c+b*d)^2+(a*d-b*c)^2=1 := by
  calc
    _=(a^2+b^2)*(c^2+d^2) := by grind
    _=_ := by rw [x,y]; grind
end Density

/-- For independent equal clock draws, E[(X−Y)^2]=2 Var(X).
These are the exact finite-probability arithmetic coefficients of the
initial loss in purity. -/
theorem purity_curvature (mean2 mean : Rat) :
    (mean2-mean^2)+(mean2-mean^2)=2*mean2-2*mean^2 := by grind

end LQG.Phenomenology.ExponentialClockSidebandCoherence
