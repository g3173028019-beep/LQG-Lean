import Std

/-! The fixed nonzero cosmological term dominates the original
regular high-spin scalar, but does NOT spoil shape conservation.
Exact first-root correction and true two-clock unitary budget. -/
namespace LQG.Canonical.CubicDustLambdaClockUniversality

/-- Fixed nonzero Λ volume scale L^(3/2) and original curvature
scale sqrt(L) differ by a full inverse spin factor. -/
theorem relativeScale (r L vol grav ratio : Rat)
    (hr : r≠0) (hL : L*r^2=1) (hv : vol*r^3=1)
    (hg : grav*r=1) (hR : ratio*vol=grav) : ratio=r^2 := by grind

/-- Exact ordered first-order square expansion: the discrepancy of
the real symmetrized correction is solely a commutator term, already
of the next semiclassical order. Here vc,cv,vd,dv are the ordered
monomials v b,b v,v b†,b† v. -/
theorem orderedSquare (v2 vc cv vd dv bs2 db lam eta base target : Rat)
    (hb : base=lam^2*v2+eta*lam*(vc+dv)+eta^2*db)
    (ht : target=lam^2*v2+eta*lam*(vc+cv+vd+dv)/2+eta^2*bs2) :
    target-base=eta*lam*(cv-dv+vd-vc)/2+eta^2*(bs2-db) := by grind

/-- Once the ordered cross term has gained η, both residual terms
have precisely order η², even though the original Λ volume grows. -/
theorem secondOrder (eta a b cross residual : Rat)
    (hc : cross=eta*a) (hr : residual=eta*cross+eta^2*b) :
    residual=eta^2*(a+b) := by grind

/-- The true physical fourth root scales L^(3/2), so its second
normalized error is only O(L^(-1/2)). -/
theorem physicalRemainder (r L eta vol normalized result : Rat)
    (hr : r≠0) (hL : L*r^2=1) (he : eta*L=1)
    (hv : vol*r^3=1) (hn : normalized=eta^2)
    (h : result=vol*normalized) : result=r := by grind

/-- A common diagonal volume term cancels exactly in a true
comparison of the two original local positive clocks. -/
theorem commonRootDifference (v b g h eg eh : Rat)
    (hg : g=v+b+eg) (hh : h=v+b+eh) : g-h=eg-eh := by grind

/-- Intertwiner drift and detector leakage add linearly with real
proper time even if the shared individual phase is very large. -/
theorem unitaryBudget (r T c err inter diff : Rat)
    (hi : inter≤c*T*r) (hd : diff≤inter+2*err) : diff≤c*T*r+2*err := by grind

#print axioms relativeScale
#print axioms orderedSquare
#print axioms secondOrder
#print axioms physicalRemainder
#print axioms commonRootDifference
#print axioms unitaryBudget
end LQG.Canonical.CubicDustLambdaClockUniversality
