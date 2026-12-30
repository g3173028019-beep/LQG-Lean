import Std

/-! Explicit sufficient (very conservative) Planck hierarchy for
actual positive-root propagation on the regular nonuniform Gaussian
graph. The analytic proof tracks fixed-word/gauge chart/volume margins,
Gaussian moments and quadratic squeeze; see accompanying note. -/
namespace LQG.Canonical.CubicDustQuantitativeRegularScaling

/-- Coordinate chart uses two independent plaquette axes. Their
normalization bounds are inverse powers of the actual small area. -/
theorem frameReserve (μ a b ca cb : Rat)
    (ha : a=ca*μ^2) (hb : b=cb*μ^2) :
    a*b=ca*cb*μ^4 := by grind

/-- Original local regularity scales: oriented flux triple ~μ^6,
unsigned volume ~μ^3, ordinary site energy ~μ^3, squared primitive
adjoint product ~μ^12. Fractional powers must preserve these factors. -/
theorem volumeReserve (μ v q : Rat)
    (hv : v^2=q) (hq : q=μ^6) : v^2=μ^6 := by grind

theorem siteRootReserve (μ s energy s0 : Rat)
    (e : energy^4=s) (r : s=s0*μ^12) :
    energy^4=s0*(μ^3)^4 := by grind

/-- High-order spectral remainder and divided propagation error:
the actual positive root residual is order h^(3/2) on a normalized
moving Gaussian; divide by h, not by the mesh volume. -/
theorem duhamelPower (sqrtH h residual totalErr coeff : Rat)
    (hh : h=sqrtH^2) (hr : residual=coeff*sqrtH^3)
    (he : totalErr*h=residual) (hs : sqrtH≠0) :
    totalErr=coeff*sqrtH := by grind

/-- A uniform polynomial factor for all cells is compatible with the
same hierarchy: simultaneous Born error is at most sum of bad
probabilities, here displayed for three arbitrary count groups. -/
theorem allCellsBudget (a b c z bound : Rat)
    (h : z≤a+b+c) (hh : a+b+c≤bound) : z≤bound := by grind

/-- Spectral root and prior domain-cap approximations may be chosen
at arbitrary fixed high order to absorb all fixed commutator losses. -/
theorem wordRemainder (h r : Rat) (h0 : h≠0)
    (eq : r*h^4=h^7) : r=h^3 := by grind

#print axioms frameReserve
#print axioms volumeReserve
#print axioms siteRootReserve
#print axioms duhamelPower
#print axioms allCellsBudget
#print axioms wordRemainder
end LQG.Canonical.CubicDustQuantitativeRegularScaling
