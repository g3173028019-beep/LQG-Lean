import Std

namespace LQG.Canonical.CubicDustBrownNarrowEnergyBand

/-- Starting with an effective band E ± C h, the homogeneous graph dilation
gives a band centred at L=sE with inverse-L half width, not width O(1). -/
theorem exactConversion (s E L C h h₀ halfWidth : Rat)
    (center : L = s*E) (hom : s*s*h = h₀)
    (band : halfWidth = s*C*h) :
    L*halfWidth = C*h₀*E := by grind

/-- The corresponding physical evolution time is sT. Its product with the
width of the two-sided band does not depend on the central energy. -/
theorem actionWidth (s T C h time halfWidth h₀ : Rat)
    (dur : time = s*T) (scale : s*s*h = h₀)
    (band : halfWidth = s*C*h) :
    time*(2*halfWidth) = 2*T*C*h₀ := by grind

/-- A time-dependent expectation contrast cannot survive projecting away
different spectral portions at the two ends. This estimate uses the SAME
projection, commutative with time evolution. The bound uses only the
change in each normalized effect reading after projection. -/
theorem projectEndpoints (pre post pre' post' δ ε : Rat)
    (launch : 1-ε ≤ pre) (finish : post ≤ ε)
    (left : pre-pre' ≤ δ) (right : post'-post ≤ δ) :
    1-2*ε-2*δ ≤ pre'-post' := by grind

/-- For t=sT, even the weaker linear speed bound requires a nonvanishing
bandwidth after rescaling by s. The analysis also gives the arcsine bound. -/
theorem speedNecessity (s t T width h₀ contrast : Rat) (ht : t = s*T)
    (effectSpeed : 2*h₀*contrast ≤ t*width) :
    2*h₀*contrast ≤ T*(s*width) := by grind

end LQG.Canonical.CubicDustBrownNarrowEnergyBand
