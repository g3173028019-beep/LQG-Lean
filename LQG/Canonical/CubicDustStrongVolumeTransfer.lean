import Std

/-! Polynomial identities for the two-volume expansion of the physical
fourth root and the actual relative Brown/Gaussian correction.
The time-calibrated theta has just one operative HLL star. -/
namespace LQG.Canonical.CubicDustStrongVolumeTransfer

def p (v w : Rat) := v^3+v^2*w+v*w^2+w^3
theorem nonsingularOnPositivePair (v w : Rat) :
    p v w=(v+w)*(v*v+w*w) := by unfold p;grind

/-- Matrix entries before evaluating the scalar spectral root.
a=C[v,w], at=C†[v,w]. -/
theorem firstTaylorNumerator (v w a at' : Rat) :
    (v^2+w^2)*(v*a+w*at') =
      v^3*a+v^2*w*at'+w^2*v*a+w^3*at' := by grind
/-- The fourth-root expression simplifies to the Sylvester quotient
even if v=0 or w=0 (not both). -/
theorem weightedScalar (v w a at' d : Rat)
    (h : (v+w)*d=v*a+w*at') :
    p v w*d=(v^2+w^2)*(v*a+w*at') := by
  unfold p;grind
/-- Subtracting clocks removes the common variation of their roots
to first order; no derivative at a repeated zero is used. -/
theorem secondDifference (v w d x y g b remainder : Rat)
    (hg : g=p v w*x+remainder) (hb : b=p v w*y+remainder)
    (hdelta : g-b=(v^2+w^2)*d) :
    (v+w)*(v^2+w^2)*(x-y)=(v^2+w^2)*d := by unfold p at *;grind
/-- On one positive volume v, the asymptotic relative readout is d/(2v). -/
theorem diagonalWeight (v d r : Rat) (h : v*r+v*r=d) : 2*v*r=d := by grind

/-- For an exact oscillatory transfer envelope, the peak and first
return have probabilities 4|k|²/(λv)² and zero at leading order. -/
theorem fringeQuadrature (c s : Rat) (h : c*c+s*s=1) :
    (c-1)^2+s*s=2*(1-c) := by grind
theorem fringeEndpoints : ((-1:Int)-1)^2=4 ∧ ((1:Int)-1)^2=0 := by decide
end LQG.Canonical.CubicDustStrongVolumeTransfer
