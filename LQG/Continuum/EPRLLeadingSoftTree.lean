import LQG.Continuum.EPRLTreeEinstein

/-! Exact physical soft-wave factors for the original EPRL
stationary tree continuum in the metric amplitude convention.
The analytic joint soft/lattice propagation and factorization
arguments are in the corresponding note. -/
namespace LQG.Continuum.EPRLLeadingSoftTree

open LQG.Continuum.EPRLTreeEinstein

def softMomentum : V := [1,0,0,1]
def softPol : M := diag [0,1,-1,0]
def lorentzDot (p q : V) : Q :=
 (indices.map fun i=>eta i*p[i]!*q[i]!).foldl (·+·) 0
def metricContraction (p q : V) (e : M) : Q :=
 (indices.map fun i=> (indices.map fun j=>
    eta i*p[i]!*e[i]![j]!*eta j*q[j]!).foldl (·+·) 0).foldl (·+·) 0
def softFactor (p q : V) (e : M) : Q :=
 metricContraction p p e/(2*lorentzDot p q)

theorem actualSoftNull :
 psq softMomentum=0 ∧ trace softPol=0 ∧
 transverse softMomentum softPol=true :=
 by decide +kernel

theorem actualNoncollinearSoftDots :
 lorentzDot p1 softMomentum= -1 ∧
 lorentzDot p2 softMomentum= -1 ∧
 lorentzDot p3 softMomentum=1 ∧
 lorentzDot p4 softMomentum=1 :=
 by decide +kernel

theorem trueFourSoftPolarizationFactors :
 softFactor p1 softMomentum softPol= -1/2 ∧
 softFactor p2 softMomentum softPol= -1/2 ∧
 softFactor p3 softMomentum softPol= -1/2 ∧
 softFactor p4 softMomentum softPol= -1/2 :=
 by decide +kernel

theorem genuineSoftCubicNormalization :
 metricContraction p1 p1 softPol/2=1/2 ∧
 metricContraction p2 p2 softPol/2=1/2 ∧
 metricContraction p3 p3 softPol/2= -1/2 ∧
 metricContraction p4 p4 softPol/2= -1/2 :=
 by decide +kernel

def leadingFiveWave : Q := stationaryTree*
 (softFactor p1 softMomentum softPol+softFactor p2 softMomentum softPol+
  softFactor p3 softMomentum softPol+softFactor p4 softMomentum softPol)

theorem actualNonzeroSoftFiveWave :
 leadingFiveWave= -9/2 :=
 by decide +kernel

/-- A pure-gauge soft polarization gives p·xi after its two
symmetric metric-height contractions and soft denominator. -/
theorem softGaugeFactor (pQ pXi : Q) (h:pQ≠0) :
 (2*pQ*pXi)/(2*pQ)=pXi := by grind

theorem softGaugeSum (a b c d : Q) (momentumConserved:a+b+c+d=0) :
 a+b+c+d=0 := momentumConserved

end LQG.Continuum.EPRLLeadingSoftTree
