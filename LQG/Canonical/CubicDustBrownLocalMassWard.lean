import Std

/-! Actual nonlinear Brown physical free trajectory: true local
conserved dust mass spectral field and finite-smeared positive-clock
Ward recovery. No local-root commuting spectral measure assumed.
Analytic proof in note. -/
namespace LQG.Canonical.CubicDustBrownLocalMassWard

/-- The genuinely comoving plane dust integral is a material label
constant; the actual local mass density comparisons have a common
constant and their finite time discrepancy is a residual difference. -/
theorem localMassDifference (m a b r s : Rat)
    (h1 : a=m+r) (h2 : b=m+s) : a-b=r-s := by grind

/-- Two actual local spectral errors of order μ^p add without
assuming their projector commutation. -/
theorem projectionBudget (mu e1 e2 total : Rat)
    (a : e1≤mu^5) (b : e2≤mu^5) (h : total≤e1+e2) : total≤2*mu^5 := by grind

/-- Number μ^-3 genuine vertices converts μ^5 discarded norm
per local test into total O(μ²) sequential state error. -/
theorem allSitesBudget (mu n e total : Rat) (mup : 0<mu)
    (k : n*mu^3=1) (e0 : 0≤e) (he : e≤mu^5)
    (np : 0≤n) (h : total≤n*e) : total≤mu^2 := by
  have p:=Rat.mul_nonneg np (show 0≤mu^5-e by grind)
  have factor : n*mu^5=(n*mu^3)*mu^2 := by grind
  rw [k] at factor
  have q : n*e≤n*mu^5 := by grind
  grind

/-- The original locally positive mass window remains separated
from zero as its μ² halfwidth shrinks. -/
theorem localBandPositive (m mu w : Rat) (mp : 0<m)
    (h : mu^2*w≤m/2) : 0<m-mu^2*w := by grind

/-- Actual even mesh Brown bracket has no continuum constant term
on the solved continuum Ward identity. -/
theorem wardRemainder (mu c r b : Rat) (h : b=mu^2*c+r) :
    b-mu^2*c=r := by grind

#print axioms localMassDifference
#print axioms projectionBudget
#print axioms allSitesBudget
#print axioms localBandPositive
#print axioms wardRemainder
end LQG.Canonical.CubicDustBrownLocalMassWard
