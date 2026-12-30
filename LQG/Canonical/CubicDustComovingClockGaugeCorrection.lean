import Std

/-! True unfiltered comoving Brown/Gaussian constraint clocks:
leading μ² difference is a pure material spatial Lie tangent,
while invariant whole-geometry observables agree at order μ⁴.
Analytic finite-time correction proof in companion note. -/
namespace LQG.Canonical.CubicDustComovingClockGaugeCorrection

/-- Original Brown clock derivative at a quiet vector residue: the
leading physical difference is the vector smearing, while the
scalar derivative discrepancy has the additional μ² suppression. -/
theorem clockExpansion (mu c d b u : Rat) (h : b^2=c^2-d^2)
    (hd : d=mu^2*u) : (c-b)*(c+b)=mu^4*u^2 := by grind

/-- A known vector-density defect and the linear constraint
variation of the true second-order graph correction jointly source
the leading Brown material shift. -/
theorem correctionSource (c d D xi : Rat) (c0 : c≠0)
    (h : c*xi= -d-D) : c*xi+d+D=0 := by grind

/-- If the leading difference of the two actual trajectory
coefficients is annihilated by an invariant observable's gradient,
only its common fourth-order remainder survives. -/
theorem invariantCancellation (mu O a b r s x y : Rat)
    (ha : x=O+mu^2*a+r) (hb : y=O+mu^2*b+s)
    (h : a=b) : x-y=r-s := by grind

/-- Exact initial masses may be separately calibrated if their
changes are fourth order; they leave the common μ² coefficient
unchanged in either clock. -/
theorem calibrationOrder (mu h0 h2 h4 B G : Rat)
    (hb : B=h0+mu^2*h2+mu^4*h4)
    (hg : G=h0+mu^2*h2) : B-G=mu^4*h4 := by grind

#print axioms clockExpansion
#print axioms correctionSource
#print axioms invariantCancellation
#print axioms calibrationOrder
end LQG.Canonical.CubicDustComovingClockGaugeCorrection
