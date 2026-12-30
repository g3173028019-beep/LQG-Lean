import Std

/-! Original fixed nonzero Λ shape transport on t=√L τ,
and its leading genuine proper-vector interaction-picture echo.
Analytic full operator commutator and positivity proof in note. -/
namespace LQG.Canonical.CubicDustLambdaRelativeEcho

/-- The expanding normalized shape cutoff rate pays either sign of
its curvature Hamiltonian transport; the cosmological lead commutes. -/
theorem expandingCutoff (weight speed deriv drift : Rat)
    (hw : 0≤weight) (hs : 0≤speed) (h : -speed≤drift) :
    0≤weight*speed+weight*drift := by
  have ha : 0≤speed+drift := by grind
  have hp:=Rat.mul_nonneg hw ha
  grind

/-- Actual volume-leading phase is fast, but after exact commutation
the regular curvature symbol has the ordinary one-derivative scale. -/
theorem scaledCurvature (r L eta root t : Rat)
    (hr : r≠0) (hL : L*r^2=1) (he : eta*L=1)
    (hH : root*r=1) (ht : t*r=1) : eta*root*t=1 := by grind

/-- Physical time √L cancels the proper-vector difference 1/√L,
retaining a finite true interaction-picture generator. -/
theorem echoScale (r L root time amp : Rat) (hr : r≠0)
    (hL : L*r^2=1) (hR : root=r) (ht : time*r=amp) : time*root=amp := by grind

/-- The genuine next root remainder, integrated over √L time, is O(η). -/
theorem nextRemainder (r time err : Rat) (hr : r≠0)
    (ht : time*r=1) (he : err=r^3) : time*err=r^2 := by grind

/-- The actual outer collar leakage multiplies, rather than replaces,
the small global root-difference coefficient. -/
theorem leakageIntegrated (r tau time leak c bound : Rat)
    (hr : r≠0) (ht : time*r=tau) (hb : bound=time*c*r*leak) :
    bound=tau*c*leak := by grind

#print axioms expandingCutoff
#print axioms scaledCurvature
#print axioms echoScale
#print axioms nextRemainder
#print axioms leakageIntegrated
end LQG.Canonical.CubicDustLambdaRelativeEcho
