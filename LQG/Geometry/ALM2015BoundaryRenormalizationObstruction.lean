import Lean
/- Same genuine external flux algebra of two orthogonal
   original C physical fillings: boundary-only renormalization
   cannot cancel their different internal AL volume. -/
namespace LQG.Geometry.ALM2015BoundaryRenormalizationObstruction

/-- If the two fillings have the same external-boundary
    observable, a coherent mixture's boundary expectation
    remains exactly that value after graph/color orthogonality. -/
theorem identicalBoundaryMixture (e b : Rat) :
    (1-e)*b+e*b=b := by grind

/-- Low filling has zero inserted volume; high filling has
    positive inserted mean d. Every boundary-only subtraction
    has the same expectation c in the two fillings. -/
theorem differentVolumeAfterSameBoundarySubtract (a d c : Rat)
    (hd : 0<d) :
    a-c<a+d-c := by grind

theorem cannotRepairBothMeans (a d c : Rat)
    (hd : 0<d) (hLow : a-c=a) :
    a+d-c≠a := by grind

/-- Each coherent interpolation retains the exact boundary
    expectations, whereas its volume excess varies with weight. -/
theorem mixedVolumeExcess (a d e : Rat) :
    (1-e)*a+e*(a+d)-a=e*d := by grind

/-- The low filling's probability above the old volume cap
    vanishes. The high filling's probability is ≥delta.
    Orthogonal graph/color superposition changes the actual
    measurement distribution despite equal boundary data. -/
theorem mixedPositiveTail (e p delta : Rat)
    (he : 0<e) (hd : 0<delta) (hp : delta≤p) :
    0<e*delta ∧ e*delta≤e*p := by
  exact ⟨Rat.mul_pos he hd,
    Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt he)⟩

/-- Variance of the internal-volume mixture using its known
    zero low branch and high moments d and v. A sharp
    subtraction by the boundary calibration cannot alter this. -/
theorem internalMixtureVariance (e d v : Rat) :
    e*(v+d*d)-(e*d)*(e*d)=e*v+e*(1-e)*d*d := by grind

theorem nonvanishingMixtureVariance (e d v : Rat)
    (he : 0<e) (he1 : e<1) (hd : 0<d) (hv : 0≤v) :
    0<e*v+e*(1-e)*d*d := by
  have h1 : 0<1-e := by grind
  have h2 := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos he h1) hd) hd
  have h3 := Rat.mul_nonneg (Rat.le_of_lt he) hv
  grind

/-- Genuine nested-region subtraction is exactly the retained
    subregion volume, not an altered total-region spectrum. -/
theorem nestedRegionDifference (retained internalV : Rat) :
    retained+internalV-internalV=retained := by grind

#print axioms identicalBoundaryMixture
#print axioms cannotRepairBothMeans
#print axioms mixedPositiveTail
#print axioms internalMixtureVariance
#print axioms nonvanishingMixtureVariance
#print axioms nestedRegionDifference
end LQG.Geometry.ALM2015BoundaryRenormalizationObstruction
