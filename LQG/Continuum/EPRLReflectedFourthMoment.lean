import Init.Grind

/-! All-Cartan power improvement for the true bivalent active
triangle vertex in the original zero-cut reflected half. The
geometry/cap estimates are analytic; these verify complete
finite hierarchy exponent comparisons. -/
namespace LQG.Continuum.EPRLReflectedFourthMoment

abbrev Q := Rat
def kappa : Q := 1/100
def gain : Q := 19/100

theorem longThirdCapMargin :
 gain < (1-2*kappa)/5 :=
 by decide +kernel

/-- In a three-node connected relative cluster, the top two
larger distances have scale a and closest pair scale b. Each
normalized bivalent marginal chooses the larger distance. -/
theorem triangleTreeMargin (a b : Q) :
 3*(a+b)-3*a=3*b := by grind

theorem deepTriangleMargin (b : Q) (hb:2/5≤b) :
 gain<3*b := by
 unfold gain
 grind

/-- The cap centered at the third node uses its longer radius
and the true closest-pair leaf; their exponents cancel so the
relative squared-angular loss depends only on b. -/
theorem capLeafPenalty (a b : Q) :
 1-2*kappa-2*a-2*(b-a) = 1-2*kappa-2*b := by
 unfold kappa
 grind

theorem connectedCapStrict (a b : Q)
 (ha:0≤a) (hab:a≤b) (hb:b≤2/5) :
 0<1-2*kappa-2*b ∧
 gain<3*(a+b)-3*a+(1-2*kappa-2*b) := by
 unfold gain kappa
 grind

def vertexDegree : Q := -(3/2+gain)
def halfDegree : Q := 5+6*vertexDegree

theorem actualHalfImprovedExponent :
 vertexDegree= -169/100 ∧ halfDegree= -257/50 :=
 by decide +kernel

theorem actualRadialTail :
 halfDegree+1= -207/50 ∧ halfDegree+4< -1 :=
 by decide +kernel

theorem momentThreshold (p : Q) (h:p<207/50) :
 halfDegree+p< -1 :=
 by
 unfold halfDegree vertexDegree gain
 grind

end LQG.Continuum.EPRLReflectedFourthMoment
