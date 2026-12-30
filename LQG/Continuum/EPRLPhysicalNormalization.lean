import LQG.Continuum.EPRLTreeEinstein

/-! Physical area normalization and the distinction between
the actual classical geometric-branch tree and canonically
normalized fixed-Planck quantum scattering. -/
namespace LQG.Continuum.EPRLPhysicalNormalization

open LQG.Continuum.EPRLTreeEinstein

/-- The actual TT polarization basis of the computed channel
has tensor norm squared two (not one). -/
theorem chosenMetricPolarizationNorm :
 contraction ex ex=2 ∧ contraction ey ey=2 :=
 by decide +kernel

/-- If K is the coefficient of the half-Einstein action and
a scales the metric amplitude into a canonical TT amplitude,
the true quadratic coefficient fixes a²=2/K. Thus the actual
four-tree metric coefficient 9/4 becomes 9/K. -/
theorem canonicalFourCoefficient (K a : Q) (hK:K≠0)
 (norm:K*a*a=2) : K*(9/4)*a^4=9/K := by
 grind

/-- The common spin/Immirzi scale fixes the normalized area
unit, and the physical Einstein coefficient is not lambda alone. -/
theorem physicalEinsteinCoefficient (h lambda gamma Gconst : Q)
 (h0:h≠0) (hG:Gconst≠0)
 (area:h*h=Gconst*lambda*gamma) :
 (lambda*gamma)/(h*h)=1/Gconst := by grind

/-- With a fixed physical area scale, the near-large-spin
area squared correction to j² is precisely one lower power. -/
theorem trueAreaCasimirCorrection (lambda a : Q)
 (hl:lambda≠0) :
 ((lambda*a)*(lambda*a+1))/(lambda*lambda)=a*a+a/lambda := by
 grind

theorem canonicalSoftFactor (K a e pp : Q)
 (h:a*a=2/K) :
 (a*e)*pp=a*(e*pp) := by grind

end LQG.Continuum.EPRLPhysicalNormalization
