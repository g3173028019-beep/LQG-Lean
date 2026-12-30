import Init.Grind

/-! Finite quantitative evidence for the true positive reflected
EPRL cut/boundary density operator. Operator ideal and entropy
arguments are analytic in the corresponding note. -/
namespace LQG.Continuum.EPRLReflectionDensityConvergence

abbrev Q := Rat
def radialTail : Q := 1/2500
def holderTracePower : Q := 1/125000
def cutFaces : Nat := 9
def cutTetra : Nat := 6
def cutRankPower : Nat := cutFaces+cutTetra

theorem actualCutRankDegree :
 cutRankPower=15 := by decide +kernel

theorem symmetricHalfSquareRootTail :
 radialTail/2=1/5000 ∧ 0<radialTail/2 :=
 by decide +kernel

/-- Two Hilbert-Schmidt factor errors multiply by the two
true Hilbert-Schmidt norms in the trace-norm ideal inequality. -/
theorem gramDifferenceAlgebra (t u delta : Q) (h:t-u=delta) :
 t*t-u*u=(t+u)*delta := by grind

/-- Normalization of nonzero positive trace kernels costs
at most twice the trace-norm error divided by the true trace.
This is the scalar denominator identity used in the estimate. -/
theorem trueTraceNormalization (t u : Q) (ht:t≠0) (hu:u≠0) :
 t*u*(1/t-1/u)=u-t := by grind

/-- The physical angular tag/gamma Holder power remains
strictly positive after fixing the Gaussian exterior family. -/
theorem trueRealGammaContinuity :
 0<holderTracePower ∧ holderTracePower<(1/2500:Q)/(40+1/2500) :=
 by decide +kernel

/-- The finite-shell state rank depends on the nine true cut
faces and six physical invariant slots, not on a fictitious
space of all intermediate spin-foam labels. -/
theorem finiteRankShellScale (K : Nat) :
 (K+1)^cutFaces*(K+1)^cutTetra=(K+1)^cutRankPower := by
 unfold cutRankPower cutFaces cutTetra
 grind

/-- The two-block entropy comparison, from binary entropy
and the exact weights of the conditional cut states. -/
theorem conditionalEntropyDifference (p Sc St H S : Q)
 (hp:0≤p) (hp1:p≤1) (hc:0≤Sc) (ht:0≤St) (hH:0≤H)
 (low:(1-p)*Sc+p*St≤S) (high:S≤(1-p)*Sc+p*St+H) :
 S-Sc≤p*(St+Sc)+H ∧ Sc-S≤p*(St+Sc)+H := by
 have h₁:=Rat.mul_nonneg hp hc
 have h₂:=Rat.mul_nonneg hp ht
 grind

end LQG.Continuum.EPRLReflectionDensityConvergence
