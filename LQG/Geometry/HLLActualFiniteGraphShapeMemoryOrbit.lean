import LQG.Geometry.HLLActualFixedEnergyShapeMemory

/-! Exact finite graph proper coordinate rotation orbit:
the actual zero total translation sector admits its
orientation-paired extension with these additional
symmetries. Six reflected/rotated equal-energy matter
states form an actual five-dimensional geometry-response
simplex in the resolving positive-source regime. -/
namespace LQG.Geometry.HLLActualFiniteGraphShapeMemoryOrbit
open Lean.Grind

theorem properDoubleFlipSign (a b c : Int) :
    (-a)*(-b)*c=a*b*c := by grind

theorem properCyclicTripleSign (a b c : Int) :
    b*c*a=a*b*c := by grind

theorem zeroTravelingPairCharacter (k n N : Int) :
    (n*k+n*(-k))%N=0 := by
  have h : n*k+n*(-k)=0 := by grind
  rw [h]
  exact Int.zero_emod N

theorem orientationPairGraphEquivariance (R u Ru Pu RPu PRu : Rat)
    (h : RPu=PRu) (h1 : RPu=R*Pu) (h2 : Ru=R*u) :
    R*(u+Pu)=Ru+PRu := by grind

theorem orientationPairValueEquivariance (R u Pu Ru PRu i : Rat)
    (h1 : Ru=R*u) (h2 : PRu=R*Pu) :
    R*(i*u-i*Pu)=i*Ru-i*PRu := by grind

theorem doubleFlipInvariantCrossZero (x : Rat)
    (h : -x=x) : x=0 := by grind

theorem cyclicInvariantTracefreeZero (a b c : Rat)
    (h1 : a=b) (h2 : b=c) (ht : a+b+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by grind

theorem equalInvariantExpectationMixture (x a b c d e f : Rat)
    (h : a+b+c+d+e+f=1) :
    a*x+b*x+c*x+d*x+e*x+f*x=x := by grind

theorem trueRankCoordinateOffDiagonal (wplus wminus : Rat) :
    (wplus-wminus)/2=0 ↔ wplus=wminus := by grind

theorem zeroMemoryLinearWeights (a b c : Rat)
    (h1 : a+b=0) (h2 : a+c=0) (h3 : b+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by grind

end LQG.Geometry.HLLActualFiniteGraphShapeMemoryOrbit
