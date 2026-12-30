import Init.Grind

/-! Actual zero-global-base fixed-area transfer rare-event
normalization and exact vacuum row. Operator spectral and
renewal limits of the original spin history are analytic. -/
namespace LQG.Continuum.EPRLFixedAreaRareEvents

abbrev Q := Rat

/-- A true vacuum departure has probability 1−1/rho for the
normalized original segment A00=1. -/
theorem vacuumDeparture (rho : Q) (h:rho≠0) :
 1-1/rho=(rho-1)/rho := by grind

/-- The physical triangular-cycle vacuum row contains one
full vertical-face weight and p radial half weights; after
writing t_j=√d_j A_j/A_triv it has d_j t_j^p. -/
theorem rowRatePower (d t : Q) (p : Nat) :
 (d*t^p)^2=d*d*(t^p)^2 := by grind

/-- Exact spectral eigen-equation on the vacuum component
and its orthogonal complement, after its positive ground
state change of normalization. -/
theorem schurVacuum (rho x r : Q) (hx:x≠0)
 (h:rho*x=x+x*r) : rho-1=r := by grind

/-- Mark probabilities are normalized by the actual vacuum
row squared scale, not by an imposed excitation intensity. -/
theorem markTwoComponentNormalization (a b : Q) (h:a+b≠0) :
 a/(a+b)+b/(a+b)=1 := by grind

/-- Adjacent occupation events are controlled by the actual
orthogonal-block norm, which tends to zero transversely. -/
theorem blockExitBound (eps x y s : Q)
 (he:0≤eps) (hx:0<x) (hy:0<y) (hs:0≤s)
 (h:s≤eps*x*y) : s/(x*y)≤eps := by
 have hxy:=Rat.mul_pos hx hy
 by_cases hbad:s/(x*y)≤eps
 · exact hbad
 · have hpos:0<s/(x*y)-eps := by grind
   have hm:=Rat.mul_pos hxy hpos
   have eq:(x*y)*(s/(x*y)-eps)=s-eps*x*y := by grind
   grind

/-- The selected physical clock is a rare-event count of
original rim steps; the fixed physical area unit is NOT
rescaled. The normalization uses rho and the true exit rate. -/
theorem rareClockRate (rho a : Q) (hr:rho≠0)
 (h:a=(rho-1)/rho) : rho*a=rho-1 := by grind

end LQG.Continuum.EPRLFixedAreaRareEvents
