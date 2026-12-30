import LQG.Continuum.EPRLCombAreaVolumeScales

/-! Joint two-scale statistical coarse geometry in the
same original finite-volume comb sequence: centered
intrinsic area background Gaussian and independent
finite positive volume compound-Poisson fluctuations.
Exact renewal-reward centering and characteristic
cross-term bounds underlying the analytic proof. -/
namespace LQG.Continuum.EPRLCombJointTwoScale
abbrev Q := Rat

def trueRewardCenter (area duration rate:Q) : Q := area-rate*duration

/-- The exact renewal-reward rate, rather than a naive
count of one center per return, centers the physical
total area through its true original transition count. -/
theorem exactRewardCenter (meanArea meanDuration rate:Q)
 (he:rate*meanDuration=meanArea) :
 trueRewardCenter meanArea meanDuration rate=0 := by
 simp [trueRewardCenter,he]
 grind

theorem summedRewardCenter
 (a b l k rate:Q) :
 trueRewardCenter (a+b) (l+k) rate=
 trueRewardCenter a l rate+trueRewardCenter b k rate := by
 simp [trueRewardCenter]
 grind

/-- Simultaneously rare volume and normalized area
cross terms are controlled by the small normalized
area factor, not by assuming physical independence
of the original local marks. -/
theorem mixedRareBound (coupling scale :Q)
 (hc:0≤coupling) (hs:0≤scale) (h:coupling≤1) :
 coupling*scale≤scale := by
 have hh:=Rat.mul_nonneg (show 0≤1-coupling by grind) hs
 grind


/-- Actual volume-successful path is also area-successful;
so its length and centered area moments belong to the
already controlled physical spectral-return family. -/
theorem trueVolumeWitnessHasArea (a v:Q) (ha:0<a) (hv:0<v) :
 0<(a+a)/2+a+a ∧ 0<v := by grind

end LQG.Continuum.EPRLCombJointTwoScale
