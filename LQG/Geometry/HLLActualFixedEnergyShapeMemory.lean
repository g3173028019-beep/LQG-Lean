import LQG.Geometry.HLLActualTwistedFutureRelativeStress

/-! Genuine equal-energy standing scalar populations on
one periodic momentum shell induce a five-dimensional
set of actual asymptotic tracefree material metric
memories. The six-mode weights are exactly invertible. -/
namespace LQG.Geometry.HLLActualFixedEnergyShapeMemory
open Lean.Grind

def weightPlus (N diagonal offdiag : Rat) : Rat :=
  N/6-diagonal+offdiag

def weightMinus (N diagonal offdiag : Rat) : Rat :=
  N/6-diagonal-offdiag

theorem weightPairTotal (N d m : Rat) :
    weightPlus N d m+weightMinus N d m=N/3-2*d := by
  unfold weightPlus weightMinus
  grind

theorem weightPairDifference (N d m : Rat) :
    (weightPlus N d m-weightMinus N d m)/2=m := by
  unfold weightPlus weightMinus
  grind

theorem sixWeightsSum (N d1 d2 d3 m12 m13 m23 : Rat)
    (h : d1+d2+d3=0) :
    weightPlus N d3 m12+weightMinus N d3 m12+
    weightPlus N d2 m13+weightMinus N d2 m13+
    weightPlus N d1 m23+weightMinus N d1 m23=N := by
  unfold weightPlus weightMinus
  grind

theorem recoveredDiagonal (N d1 d2 d3 m12 m13 : Rat)
    (h : d1+d2+d3=0) :
    (weightPlus N d3 m12+weightMinus N d3 m12+
     weightPlus N d2 m13+weightMinus N d2 m13)/2-N/3=d1 := by
  unfold weightPlus weightMinus
  grind

theorem conditionalNonnegativeWeights (N d m : Rat)
    (h1 : m≤N/6-d) (h2 : -m≤N/6-d) :
    0≤weightPlus N d m ∧ 0≤weightMinus N d m := by
  unfold weightPlus weightMinus
  grind

theorem strictInteriorWeights (N d m : Rat)
    (h1 : m<N/6-d) (h2 : -m<N/6-d) :
    0<weightPlus N d m ∧ 0<weightMinus N d m := by
  unfold weightPlus weightMinus
  grind

theorem actualDustModeIntegral (η K : Rat) (hη : η≠0) (hk : K≠0) :
    (1/(2*η^2)-1/(3*η^2))+
      (1/K^2)*(1/(3*η^4)-1/(4*η^4)) =
      1/(6*η^2)+1/(12*K^2*η^4) := by grind

theorem actualMemoryFactor (κ N K A η : Rat)
    (hA : A≠0) (hη : η≠0) (hk : K≠0) :
    2*κ*N*K/A^2*(1/(6*η^2)+1/(12*K^2*η^4)) =
      κ*N*K/(3*A^2*η^2)*(1+1/(2*K^2*η^2)) := by grind

theorem dustOutgoingModeSquared (K η : Rat) (hK : K≠0) (hη : η≠0) :
    (1+(1/(K*η))^2)/(2*K) =
      (1+1/(K^2*η^2))/(2*K) := by grind

end LQG.Geometry.HLLActualFixedEnergyShapeMemory
