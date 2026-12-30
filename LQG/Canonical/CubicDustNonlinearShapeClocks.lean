import Std

namespace LQG.Canonical.CubicDustNonlinearShapeClocks

/-- Quartic at the negative-cosine branch, homogenized in v/d. -/
def negPoly (v d : Rat) : Rat :=
  14*v^4 - 110*v^3*d + 11*v^2*d^2 - 100*v*d^3 + 57*d^4

/-- Both Bernstein forms are positive for nonnegative a,b not both zero.
Their common normalized argument ranges from 7/10 to 1. They place the
fundamental shear frequency strictly between one half and one radial unit. -/
theorem shearAboveHalfRadial (a b : Rat) :
    -negPoly (7*a+10*b) (10*(a+b)) -
       64*(7*a+10*b)^2*(10*(a+b))^2 =
    106186*a^4 + 837220*a^3*b + 1977900*a^2*b^2 +
       1888000*a*b^3 + 640000*b^4 := by
  unfold negPoly
  grind

theorem shearBelowRadial (a b : Rat) :
    negPoly (7*a+10*b) (10*(a+b)) +
       256*(7*a+10*b)^2*(10*(a+b))^2 =
    834614*a^4 + 3732380*a^3*b + 6258900*a^2*b^2 +
       4640000*a*b^3 + 1280000*b^4 := by
  unfold negPoly
  grind

/-- Exact final comparison for two independent pullbacks of the actual
fourth-order Hamiltonian jet. e=e* (1-delta), omega/omega*=1+s delta+o(delta).
Face branch s is between 3 and 7/2; body branch s is between -2/3 and -1/2. -/
def faceNum : Nat := 162409186478391545094915528525186037714972428562618617940275951
def faceDen : Nat := 46692485904277259590500258692016922294413044482640485153701244
def bodyAbsNum : Nat := 73319994514271359319379490374423079030129326028170824093
def bodyDen : Nat := 111628997567202473460164660605615853488619889686041596108

theorem separatedClockDrift :
    3*faceDen < faceNum ∧ 2*faceNum < 7*faceDen ∧
    bodyDen < 2*bodyAbsNum ∧ 3*bodyAbsNum < 2*bodyDen := by decide

/-- The three phase-shifted face readouts have zero trace and constant
leading summed square once y stands for sqrt(3) sin(t). -/
theorem rotatingGeometry (x y : Rat) :
    2*x + (-x+y) + (-x-y)=0 ∧
    (2*x)^2 + (-x+y)^2 + (-x-y)^2=6*x^2+2*y^2 := by
  constructor <;> grind

end LQG.Canonical.CubicDustNonlinearShapeClocks
