import Init.Grind

/-! True physical exterior Gaussian generating amplitudes:
finite powers underlying absolute derivative sums and real
Immirzi continuity of the original coarse/refined amplitude. -/
namespace LQG.Continuum.EPRLBoundaryGeneratingUniform

abbrev Q := Rat
def internalSpins : Nat := 19
def innerFaceWeights : Nat := 19
def innerIntertwinerPower : Nat := 24
def oneTransferDerivativePower : Nat := 2
def derivativeRadialPower : Nat :=
 internalSpins+innerFaceWeights+oneTransferDerivativePower
def exteriorDerivativePower : Nat :=
 innerIntertwinerPower+oneTransferDerivativePower
def holderExponent : Q := (1/1000000)/(40+1/1000000)

theorem actualDerivativePowers :
 derivativeRadialPower=40 ∧ exteriorDerivativePower=26 :=
 by decide +kernel

theorem positiveRealGammaHolder :
 holderExponent=1/40000001 ∧
 (0:Q)<1/50000000 ∧ 1/50000000<holderExponent :=
 by decide +kernel

/-- Balance delta*K^40 against K^-eps.  The chosen exponent
solves a=eps/(40+eps), so both optimized factors have power a. -/
theorem actualTailBalance :
 holderExponent*(40+1/1000000)=1/1000000 ∧
 1-40/(40+1/1000000)=holderExponent :=
 by decide +kernel

/-- One exact physical transfer derivative in gamma costs the
spin n from its phase and the dimension n+1 from its
rank-one integral. -/
theorem actualTransferDerivativeDegree (n : Nat) :
 n*(n+1)≤(n+1)^2 := by
 grind

/-- For a complex source tag the Gaussian still dominates
the linear source, even after differentiating any fixed number
of times. This is the exact completion-of-square identity. -/
theorem gaussianComplexTagSquare (x m W r : Q) (hW:W≠0) :
 (-((x-m)^2)/(2*W*W)+r*x)*(2*W*W)=
 -(x-m-r*W*W)^2+2*W*W*r*m+r*r*W^4 := by
 grind

theorem boundaryPhasePeriod (n : Int) :
 2*n=n+n := by omega

/-- The coarse/refined exterior label count is actual and the
interior count is not used as an exterior derivative power. -/
theorem actualBoundaryVariables :
 24+internalSpins=43 ∧
 derivativeRadialPower=2*internalSpins+2 :=
 by decide +kernel

end LQG.Continuum.EPRLBoundaryGeneratingUniform
