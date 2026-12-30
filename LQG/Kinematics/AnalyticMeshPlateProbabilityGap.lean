import LQG.Kinematics.AnalyticMeshPlateFourthCumulant
/-! Quantitative no-probability-Cauchy test without assuming the
fluctuation is Gaussian at finite n. Two different normalized plate
readings have covariance zero and individual fourth moment at most 3.
A pointwise quartic majorant then forces a visible probability gap. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
attribute [local instance] Classical.propDecidable
private theorem nn (x:R):0≤x*x:=by
 by_cases h:0≤x;exact OrderedRing.mul_nonneg h h
 have q:=OrderedRing.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind);grind
theorem fourth_difference (x y:R):fourth (x-y)≤8*(fourth x+fourth y):=by
 have a:=nn (x+y);have b:=nn (x*y);have c:=nn (x*x-y*y)
 have u:0≤2*(x*x+y*y):=by have s:=nn x;have t:=nn y;grind
 have z:(x-y)*(x-y)≤2*(x*x+y*y):=by grind
 have t:=OrderedRing.mul_nonneg (show 0≤2*(x*x+y*y)-(x-y)*(x-y) by grind)
              (show 0≤2*(x*x+y*y)+(x-y)*(x-y) by have t:=nn (x-y);grind)
 dsimp [fourth];grind
theorem clipped (d:R):96*(d*d)≤96+fourth d+2304*(if 1<d*d then 1 else 0):=by
 have x:=nn (d*d-48);have y:=nn (d*d)
 split <;> dsimp [fourth] <;> grind
theorem probability_gap (p edgeMoment:R)(fourth_bound:edgeMoment≤48)
 (integrated:96*2≤96+edgeMoment+2304*p):1≤48*p:=by grind
#print axioms fourth_difference
#print axioms clipped
#print axioms probability_gap
end LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
