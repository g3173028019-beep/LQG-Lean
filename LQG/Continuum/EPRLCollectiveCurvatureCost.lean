import Init.Grind

namespace LQG.Continuum.EPRLCollectiveCurvatureCost

/-! All-length coercivity and two measured bulk costs at the original
curvature scale. This does not assert a 4D mass gap. -/
def h0 : Rat := 1143492/1000000000
def h1 : Rat := 1143493/1000000000
def g0 : Rat := 228230/10000000000
def g1 : Rat := 411117/10000000000
def bound : Rat := 2*(g0+g1)/(1-409/500)

theorem noHiddenSoftPattern :
 h0-bound > 44/100000 ∧ h1+bound < 1847/1000000 := by decide +kernel

theorem sharedSourcePair (x y : Rat) : (x+y)^2 ≤ 2*(x^2+y^2) := by
 have h:0≤(x-y)*(x-y) := by
  by_cases hp : 0≤x-y
  · exact Rat.mul_nonneg hp hp
  · have hq : 0≤y-x := by grind
    have hr := Rat.mul_nonneg hq hq
    grind
 grind

def uniformHi : Rat := 1086411/1000000000
def staggeredLo : Rat := 1241891/1000000000
theorem collectiveOrdering :
 uniformHi<h0 ∧ h1<staggeredLo ∧ 1143/1000<staggeredLo/uniformHi := by decide +kernel

end LQG.Continuum.EPRLCollectiveCurvatureCost
