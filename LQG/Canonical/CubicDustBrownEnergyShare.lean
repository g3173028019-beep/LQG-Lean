import Std

namespace LQG.Canonical.CubicDustBrownEnergyShare

/-- Spectral entry of 2∫ exp(−tH) h_i exp(−tH)dt on two strictly
positive total-energy eigenspaces. At the total vacuum use zero. -/
def entry (e f h : Rat) : Rat := if e+f=0 then 0 else 2*h/(e+f)

theorem lyapunov (e f h : Rat) (live : e+f ≠ 0) :
    (e+f)*entry e f h=2*h := by
  simp [entry,live]
  grind

theorem rescale (s e f h : Rat) (spos : s ≠ 0) (live : e+f ≠ 0) :
    entry (s*e) (s*f) (s*h)=entry e f h := by
  have live' : s*e+s*f ≠ 0 := by grind
  simp [entry,live,live']
  grind

/-- Positive two-level Gram determinant of the heat kernel after
clearing e f (e+f)^2; mixed energy coherences retain weight 2/(e+f).
It is not arbitrary projection onto a common spectrum of the h_i. -/
theorem twoLevelGram (e f : Rat) :
    (e+f)*(e+f)-4*e*f=(e-f)*(e-f) := by grind

/-- A conserved readout gives a single real value in the two states.
Distance below a half cannot accommodate limiting readings zero and one. -/
theorem halfBarrier (v err : Rat) (high : 1-v ≤ err) (low : v ≤ err) :
    1/2 ≤ err := by grind

end LQG.Canonical.CubicDustBrownEnergyShare
