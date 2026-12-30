import LQG.Continuum.EPRLThreeClampReggeConcentration

/-! Finite-spin size of the physical unmeasured Regge tube. These
rational kernels control the beta middle and the coherent POVM error. -/
namespace LQG.Continuum.EPRLReggeMetricResolution

theorem betaMiddle (a t : Rat) (ha : 0≤a) (hb : a≤1/2)
    (h1 : a≤t) (h2 : t≤1-a) : a/2≤t*(1-t) := by
  have p := Rat.mul_nonneg (show 0≤t-a by grind) (show 0≤1-a-t by grind)
  have q := Rat.mul_nonneg ha (show 0≤1/2-a by grind)
  grind

/-- The real binomial generating functions for the two poles give the
same loss factor with probabilities p and 1-p. -/
theorem polePGF (p r : Rat) :
    1-p+p*r=1-(1-r)*p ∧ p+(1-p)*r=1-(1-r)*(1-p) := by
  constructor <;> grind

/-- Removing a fixed positive classical volume from the square root
hardly enlarges the error: (u-v)^2 v^2 <= (u^2-v^2)^2 for u,v>=0. -/
theorem positiveTarget (u v : Rat) (hu : 0≤u) (hv : 0≤v) :
    (u-v)^2*v^2≤(u^2-v^2)^2 := by
  have sq : 0≤(u-v)^2 := by
    by_cases nonneg : 0≤u-v
    · have p := Rat.mul_nonneg nonneg nonneg
      grind
    · have nonneg' : 0≤v-u := by grind
      have p := Rat.mul_nonneg nonneg' nonneg'
      grind
  have h := Rat.mul_nonneg sq (Rat.mul_nonneg hu (show 0≤u+2*v by grind))
  grind

/-- Squaring the true symbol intertwining mismatch needs only first
powers (operator order is retained by writing the two terms). -/
theorem secondPowerError (a b e : Rat) (h : a-b=e) :
    a^2-b^2=a*e+e*b := by rw [← h]; grind

end LQG.Continuum.EPRLReggeMetricResolution
