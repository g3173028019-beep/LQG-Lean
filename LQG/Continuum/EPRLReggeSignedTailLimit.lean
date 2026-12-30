import Init
namespace LQG.Continuum.EPRLReggeSignedTailLimit
/-- If both endpoint cut charges vanish, the phase coefficient in r and t vanishes. -/
theorem zeroTipPhase (ac am mc r t : Int) (ha : ac+am=0) (hc : ac+mc=0) :
    ac*r+am*t+mc*(r-t)=0 := by
  have h1 : am = -ac := by omega
  have h2 : mc = -ac := by omega
  simp only [h1,h2,Int.mul_sub,Int.neg_mul]
  omega
theorem independentGaugeCount : (5*4)/2 = 10 := by decide
/-- From sinh²(r)~exp(2r)/4 and the factor 1/2 in the tail integral. -/
theorem radialDenominator : 4*2=8 := by decide
end LQG.Continuum.EPRLReggeSignedTailLimit
