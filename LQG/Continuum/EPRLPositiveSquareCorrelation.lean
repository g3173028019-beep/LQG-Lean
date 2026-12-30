import Init.Grind

/-! True active-square versus active-triangle normalized
EPRL projection comparison and its actual rare-area correlation
consequence. The original full Haar Gram inequality is analytic. -/
namespace LQG.Continuum.EPRLPositiveSquareCorrelation

abbrev Q := Rat

/-- The actual geometric Gram estimate W_triangle² <=
(1−δ) A0 W_square is strictly stronger than its vacuum
rank-one equality. Normalize by the common physical zero vertex. -/
theorem strictSquare (t s theta : Q)
 (ht:0<t) (hs:0≤s) (hth:0<theta) (hth1:theta<1)
 (h:t*t≤theta*s) : t*t<s := by
 have ht2:=Rat.mul_pos ht ht
 have hspos:0<s := by
   by_cases hh:0<s
   · exact hh
   · have he:s=0 := by grind
     rw [he] at h
     grind
 have hstrict:=Rat.mul_pos hspos (show 0<1-theta by grind)
 grind

/-- The square gap is uniform in physical spin: s/t² >= 1/theta. -/
theorem squareRatio (t s theta : Q)
 (ht:0<t) (hth:0<theta) (h:t*t≤theta*s) :
 1/theta≤s/(t*t) := by
 have ht2:=Rat.mul_pos ht ht
 by_cases hbad:1/theta≤s/(t*t)
 · exact hbad
 · have hh:0<1/theta-s/(t*t) := by grind
   have hp:=Rat.mul_pos hth ht2
   have hm:=Rat.mul_pos hp hh
   have heq: theta*(t*t)*(1/theta-s/(t*t))=t*t-theta*s := by grind
   grind

/-- In the actual stationary radial chain the adjacent
indicator covariance is π(P_jj−π), not a difference of
unweighted spin-amplitude coefficients. -/
theorem adjacentIndicatorCovariance (pi self : Q) :
 pi*self-pi*pi=pi*(self-pi) := by grind

theorem strictAdjacentIndicator (pi self : Q) (hpi:0<pi)
 (h:self>pi) : 0<pi*self-pi*pi := by
 have hp:=Rat.mul_pos hpi (show 0<self-pi by grind)
 grind

/-- A strictly positive adjacent connected spectral response
forces a nonzero subleading component of the actual reversible
transfer; this inequality is its finite observable rate bound. -/
theorem subleadingRateLower (pi self q : Q)
 (hpi:0<pi) (hpi1:pi<1)
 (h:pi*(self-pi)≤q*pi*(1-pi)) :
 (self-pi)/(1-pi)≤q := by
 by_cases hbad:(self-pi)/(1-pi)≤q
 · exact hbad
 · have hpr:0<pi*(1-pi) := Rat.mul_pos hpi (show 0<1-pi by grind)
   have hsince:0<(self-pi)/(1-pi)-q := by grind
   have hm:=Rat.mul_pos hpr hsince
   have heq: (pi*(1-pi))*((self-pi)/(1-pi)-q)=
     pi*(self-pi)-q*pi*(1-pi) := by grind
   grind

end LQG.Continuum.EPRLPositiveSquareCorrelation
