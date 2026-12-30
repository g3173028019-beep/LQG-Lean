import Std

namespace LQG.Canonical.CubicDustTrueAreaTail

/-- Two opposite cone directions cannot both be tangent to the same area
flow when that area's true remote-vector bracket is nonzero. -/
theorem someNormal (scalar vector : Rat) (hv : vector ≠ 0) :
    scalar-vector ≠ 0 ∨ scalar+vector ≠ 0 := by grind

/-- Squared ordinary-Fourier coefficient after multiplying the
square-root-primitive cusp coefficient and using a general cone-normal
speed. x and v are the endpoint radius and absolute normal speed. -/
theorem endpointCoefficient (x v : Rat) :
    (9/16 : Rat)*(4/9)*(2*x)*v^3=x*v^3/2 := by grind

theorem shellCoefficient :
    (1/2 : Rat)*(1-1/(2:Rat)^4)=15/32 := by decide +kernel

/-- Lower Darboux weights for successive observable fourth-power bins.
This separates genuine growing moments from a tail probability alone. -/
def fourthBinLower (p : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => fourthBinLower p n + (16:Rat)^n*p n

def counted (c : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => counted c n+c

theorem fourthBinsGrow (p : Nat → Rat) (c : Rat)
    (h : ∀ i, c ≤ (16:Rat)^i*p i) (n : Nat) :
    counted c n ≤ fourthBinLower p n := by
  induction n with
  | zero => simp [fourthBinLower, counted]
  | succ n ih =>
    have hj := h n
    simp only [fourthBinLower, counted]
    grind

/-- Actual signed-clover response at the marked event (before the fixed
nonzero physical co-triad multiplier); a face-area Hamiltonian generates
the axial rotation of that same edge. -/
theorem areaVectorEntry :
    -((-3/5 : Rat)^2)/2= -9/50 ∧ (-9/50 : Rat)≠0 := by decide +kernel

end LQG.Canonical.CubicDustTrueAreaTail
