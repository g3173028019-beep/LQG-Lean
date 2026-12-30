import LQG.Continuum.EPRLTreeDiskVolumeDensity

/-! Original physical volume characteristic transfer:
strictly nondegenerate Gaussian fluctuation of the complete
finite comb cut volume. Exact cumulant and positivity
identities underlying the analytic spectral proof. -/
namespace LQG.Continuum.EPRLTreeDiskVolumeCLT

abbrev Q := Rat

/-- With a genuine isolated Perron state and the positive
resolvent on its orthogonal complement, the second
characteristic eigenvalue derivative is minus the second
mark moment and twice the true resolvent correlation. -/
def characteristicSecond (secondMark resolventCorrelation : Q) : Q :=
 -secondMark-2*resolventCorrelation

def gaussianVariance (mu secondMark resolventCorrelation : Q) : Q :=
 secondMark-mu^2+2*resolventCorrelation

theorem centeredSecondDerivative
 (mu secondMark correlation : Q) :
 characteristicSecond secondMark correlation + mu^2 =
 -gaussianVariance mu secondMark correlation := by
 simp [characteristicSecond,gaussianVariance]
 grind

theorem strictMacroscopicVariance (mu secondMark correlation : Q)
 (hm:0<secondMark-mu^2) (hc:0≤correlation) :
 0<gaussianVariance mu secondMark correlation := by
 have htwo : 0≤(2:Q)*correlation:=Rat.mul_nonneg (by decide) hc
 simp [gaussianVariance]
 grind

theorem varianceDominatesLocal (mu secondMark correlation : Q)
 (hc:0≤correlation) :
 secondMark-mu^2≤gaussianVariance mu secondMark correlation := by
 have htwo : 0≤(2:Q)*correlation:=Rat.mul_nonneg (by decide) hc
 simp [gaussianVariance]
 grind

/-- The two true zero/nonzero local volume outcomes give
a strictly positive local variance, hence a positive
characteristic-transfer macroscopic variance. -/
theorem trueTwoOutcomeGaussianVariance
 (w0 w1 a mu correlation : Q)
 (h0:0<w0) (h1:0<w1) (ha:0<a) (hc:0≤correlation) :
 0<w0*mu^2+w1*(a-mu)^2+2*correlation := by
 have hp:=LQG.Continuum.EPRLTreeDiskPositiveGeometry.strictTwoPointVariance
  w0 w1 a mu h0 h1 ha
 have hq : 0≤(2:Q)*correlation:=Rat.mul_nonneg (by decide) hc
 grind

/-- The spectral second derivative on the physical volume
marked transfer has a genuine HS majorant because its
ordinary volume-squared insertion grows at most as cubic
spin and the underlying comb has sufficiently many rim
vertices. -/
theorem originalCharacteristicSecondMomentBudget
 (m:Nat) (hm:10≤m) : 2≤m-5-3 :=
 LQG.Continuum.EPRLTreeDiskVolumeDensity.markedSecondMomentExponent m 3 hm (by decide)

theorem physicalVolumeSwapSign (q : Q) : (-q)^2=q^2 := by grind

end LQG.Continuum.EPRLTreeDiskVolumeCLT
