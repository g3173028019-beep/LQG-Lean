import Std

namespace LQG.Canonical.ImprovedDustQuantumVolumeHistory

/-- In this rank-three example the lowest-volume readout alone misses
a real coherence. The parabolic circle has x=x^2+y^2. -/
theorem invisibleCircle (x y : Rat) (h : x=x^2+y^2) :
    4*x*y - 4*(x^2+y^2)*y = 0 := by grind

/-- Nine freely evolved volume probabilities, with independently
positive row normalizations cleared. Columns are three diagonal
entries and the real, then imaginary, 12/13/23 coherences. -/
def rows : List (List Int) := [
 [25,20,9,20,-18,12,40,24,24],
 [25,20,81,-20,54,36,-40,-72,72],
 [5,36,5,-12,6,12,-24,-8,24],
 [5,100,45,-20,-18,-60,-40,24,-120],
 [25,980,2601,-140,-306,-1428,-280,408,-2856],
 [4,8,9,8,0,12,8,12,12],
 [2,1,0,2,0,0,2,0,0],
 [1,0,1,0,0,0,0,-2,0],
 [25,80,144,80,72,192,40,96,96]]

def restore : List (List Int) := [
 [-74376,64416,-290160,130848,-4872,737280,-1105920,1474560,-30720],
 [40482,-29832,140220,-60456,2274,-368640,552960,-737280,15360],
 [180,-720,5400,-3600,180,0,0,0,0],
 [-15336,-11664,38880,-17712,648,0,276480,0,0],
 [14886,-536,22260,-11128,422,-122880,184320,-430080,5120],
 [-3546,3096,-26460,12888,-522,46080,-184320,276480,0],
 [69471,-37836,181170,-82908,3087,-552960,691200,-1105920,23040],
 [-37098,31848,-142380,63624,-2346,368640,-552960,599040,-15360],
 [2223,-2988,21330,-10044,351,-23040,92160,-138240,0]]

def value (matrix : List (List Int)) (i j : Nat) : Int :=
  (matrix[i]?.getD [])[j]?.getD 0

def checkProduct : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j =>
    ((List.range 9).map fun k => value restore i k * value rows k j).sum ==
      (if i=j then (276480 : Int) else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ninePhysicalReadoutsInvert : checkProduct = true := by decide +kernel

end LQG.Canonical.ImprovedDustQuantumVolumeHistory
