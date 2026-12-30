import Std

namespace LQG.Canonical.CubicDustTorusHorizon
open Lean.Grind

/-- Isotropic expansion rate but independently chosen rectangular torus
periods. Face i is the PRODUCT of the two transverse smeared lengths. -/
theorem transversePair (L M sx sy hx hy beta : Rat)
    (a : hx*beta*L≠0) (b : hy*beta*M≠0) :
    (L*M)*(sx/(hx*beta*L/2))*(sy/(hy*beta*M/2))*(beta^2*hx*hy)=
      4*sx*sy := by grind

/-- Three plaquette/Casimir pairs recover the squared magnitudes of the
three directional Hubble rates from their pair products. -/
theorem eachHubble (x y z : Rat) (hy : y≠0) (hz : z≠0) :
    (x*y)*(x*z)/(y*z)=x^2 := by grind

/-- Equal true total volumes, unequal shortest-cycle multiplicities:
these side triples are not permutations once d>1. -/
theorem volumeMatch (L d : Rat) :
    L*(d^2*L)*L=(d*L)*(d*L)*L := by grind

theorem secondShortCycle (L d : Rat) (hL : 0<L) (hd : 1<d) :
    L<d*L := by
  have h1 : 0<d-1 := by grind
  have hp := OrderedRing.mul_pos h1 hL
  grind

theorem aliasSquare (c : Nat) : (1+c)^2 = 1+c*(2+c) := by grind

/-- The compact causal classification uses any positive, finite
future conformal range between the short and long physical periods.
It needs no value for the time of a future singularity. -/
theorem horizonSeparation (L d n chi : Rat) (short : n*L<chi)
    (long : chi<n*d*L) (dpos : 1≤d) (pos : 0≤n*L) :
    n*L<chi ∧ chi<n*d*L ∧ chi<n*d^2*L := by
  constructor
  · exact short
  constructor
  · exact long
  · have h1 : 0≤d-1 := by grind
    have h2 : 0≤d := by grind
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg h1 h2) pos
    grind

/-- Two measured circumferences plus total volume determine the third,
as long as the oriented periods are nonzero. -/
theorem recoverLast (L M Z V : Rat) (hL : L≠0) (hM : M≠0)
    (h : V=L*M*Z) : V/(L*M)=Z := by grind

end LQG.Canonical.CubicDustTorusHorizon
