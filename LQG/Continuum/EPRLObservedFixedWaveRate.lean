import Init.Grind

namespace LQG.Continuum.EPRLObservedFixedWaveRate

/-! Scalar algebra for adding actual analytic exterior spin packets to the
unchanged curvature saddle and controlling the resulting finite-curvature rate. -/
def cmul (x y:Rat×Rat) : Rat×Rat := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

theorem squareAdjustment (a b : Rat) (η : Rat) :
 (cmul (η*a,η*b) (a,b)).1=η*(a*a-b*b) ∧
 (cmul (η*a,η*b) (a,b)).2=2*η*a*b := by
 dsimp [cmul];grind

theorem zeroCompatibleVariation (a b c : Rat) (x:a≤0) (y:b≤0) (z:c≤0)
    (h:a+b+c=0) : a=0 ∧ b=0 ∧ c=0 := by grind

theorem rateBeatsCollar (I c : Rat) (hi:0≤I) (hc:2*I<c) :
 0<c ∧ 0<c-I := by grind

theorem widthTimesSource (ε b w g : Rat) (h:w=ε*(g+b))
   (r:0≤ε) (k:0≤b) (p:-b≤g) (q:g≤b) :
   0≤w ∧ w≤2*ε*b := by
 have x:=Rat.mul_nonneg r (show 0≤g+b by grind)
 have y:=Rat.mul_nonneg r (show 0≤b-g by grind)
 grind

end LQG.Continuum.EPRLObservedFixedWaveRate
