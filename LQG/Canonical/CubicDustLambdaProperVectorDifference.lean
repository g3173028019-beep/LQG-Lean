import Std

/-! Leading actual positive-clock difference at fixed nonzero Λ is
the genuine natural OUTPUT vector proper master on a regular shell.
The true root Sylvester and finite-domain comparison are in note. -/
namespace LQG.Canonical.CubicDustLambdaProperVectorDifference

/-- A vector half-order word squared over actual AL volume is a
first-inverse-half-spin physical quantity. -/
theorem properScale (r w V m : Rat) (hr : r≠0)
    (hw : w*r=1) (hv : V*r^3=1) (hm : m*V=w^2) : m=r := by grind

/-- The second normalized correction of a cosmological-leading root
has the same physical order as the actual proper vector master. -/
theorem physicalDifferenceScale (r V eta diff : Rat) (hr : r≠0)
    (hv : V*r^3=1) (he : eta=r^2) (hd : diff=V*eta^2) : diff=r := by grind

/-- The next absolute error is order inverse spin^(3/2). -/
theorem nextScale (r V eta err : Rat) (hr : r≠0)
    (hv : V*r^3=1) (he : eta=r^2) (hd : err=V*eta^3) : err=r^3 := by grind

/-- Exact ordered Sylvester identity: P(P−Q)+(P−Q)Q=P²−Q².
The two mixed ordered monomials are identical and cancel, so no
operator commutation premise is being used. -/
theorem sylvesterCancel (pp pq qq lhs rhs : Rat)
    (hl : lhs=pp-pq) (hr : rhs=pq-qq) : lhs+rhs=pp-qq := by grind

/-- A genuine positive proper-master value with strict margin over
the certified remainder yields a strict actual clock energy difference. -/
theorem energyDifferencePositive (k master err G B : Rat)
    (hm : err<k*master) (h : k*master-err≤G-B) : B<G := by grind

/-- Absolute regulator effect on the normalized inverse is another
small order; the actual weight is never put on the wrong input. -/
theorem regulatorIdentity (v e rv rve : Rat)
    (hv : v*rv=1) (he : (v+e)*rve=1) : rve-rv= -e*rv*rve := by grind

#print axioms properScale
#print axioms physicalDifferenceScale
#print axioms nextScale
#print axioms sylvesterCancel
#print axioms energyDifferencePositive
#print axioms regulatorIdentity
end LQG.Canonical.CubicDustLambdaProperVectorDifference
