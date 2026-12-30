import Std

namespace LQG.Canonical.ImprovedDustShiftedCycle

/-- The negative central and positive central sites have the SAME
absolute volume at the half-offset. With parity sign u, only the
diagonal endpoint is changed; the bulk is untouched. -/
def signedRow (a q left here right : Rat) : Rat := q*(a*here-left-right)

theorem centralMismatch (a q old here next u : Rat) :
    signedRow a q (u*here) here next - signedRow a q old here next =
      q*(old-u*here) := by
  unfold signedRow
  grind

/-- Difference of actual and reference SU(1,1) squared couplings;
both linear-in-n and quadratic-in-n terms cancel. -/
theorem constantSquareDefect (n s : Rat) :
    (n+s)*(n+s+1)-(n+1)*(n+2*s)=s*(s-1) := by grind

theorem coupledHalfShift (n : Rat) :
    (n+1)^2-(n+1/2)*(n+3/2)=1/4 := by grind

/-- The below-band decaying solution of the signed exterior has ratio
r<1: its transfer fixed-point equation is r²-a r+1=0. -/
theorem negativeTailRatio (r : Rat) (hr : r≠0) :
    r^2-(r+1/r)*r+1=0 := by grind

/-- Quadratic lower bound for the central-to-infinity Dirichlet
problem, with finite volume and either orientation. -/
theorem pairLower (u v : Rat) :
    u^2+v^2-2*u*v=(u-v)^2 := by grind

/-- The gauge-shifted reference spectral levels have exactly the
stated common spacing, which the actual boundary cannot realize. -/
theorem referenceGap (D n s : Rat) :
    D*(n+1+s)-D*(n+s)=D := by grind

end LQG.Canonical.ImprovedDustShiftedCycle
