import Init.Grind
namespace LQG.Continuum.EPRLReggeMetricCentralStar

/-- Eliminate the direction cosine; no division by the small transverse area. -/
theorem metricQuartic (h s u b z : Rat)
    (hbase : 4*s^2*z - (h^2-s^2-z)^2 = b - u*z) :
    z^2-(2*(h^2+s^2)+u)*z+(h^2-s^2)^2+b=0 := by grind

/-- Discriminant avoids cancellation between h^4 terms. -/
theorem disc (h s n u : Rat) :
    (2*(h^2+s^2)+u)^2-4*((h^2-s^2)^2+n^2*h^2) =
      4*h^2*(4*s^2-n^2)+4*(h^2+s^2)*u+u^2 := by grind

/-- For an isosceles face of area h with squared base b, the other two squared sides are l. -/
theorem altitude (b h l : Rat) (hface : 4*b*l=16*h^2+b^2) :
    b*(4*l-b)=16*h^2 := by grind

end LQG.Continuum.EPRLReggeMetricCentralStar
