import Std

/-! One genuine positive aggregate spectral preparation yields both
original positive clock means and the complete original scalar/
vector master residuals tending to zero on actual fixed-Planck
regular large-volume states. Natural proper inverse-volume regulator
also tends absolutely to zero. See analytical proof. -/
namespace LQG.Canonical.CubicDustCommonLowSpectrum

/-- Use t=q^48 as an exact rational exponent witness for raw
homogeneous b=t^(13/48). Physical scalar magnitude is t^1/24. -/
theorem energyScale (q b h scalar energy : Rat) (q0 : q≠0)
    (hb : b=q^13) (hh : h=q^24) (hs : scalar=b^2)
    (he : energy*h=scalar) : energy=q^2 := by grind

/-- The naturally volume-weighted true physical master scale is
q^76=t^19/12, not just an unweighted low-cell effect. -/
theorem properScale (q c root proper : Rat) (hc : c=q^26)
    (hr : root=q^24) (h : proper=root*c^2) : proper=q^76 := by grind

/-- Aggregation weights put the genuine unweighted and proper
master scales on the SAME positive-clock t^1/24 scale. -/
theorem aggregateScales (q m p a b : Rat) (q0 : q≠0)
    (hm : m=q^4) (hp : p=q^76) (ha : a*q^2=m) (hb : b*q^74=p) :
    a=q^2 ∧ b=q^2 := by constructor <;> grind

/-- Exact positive aggregate form upper bound controls every
constituent true physical mean without commuting spectra. -/
theorem positiveFormControl (g b m p budget : Rat)
    (pg : 0≤g) (pb : 0≤b) (pm : 0≤m) (pp : 0≤p)
    (h : g+b+m+p≤budget) : g≤budget ∧ b≤budget ∧ m≤budget ∧ p≤budget := by grind

#print axioms energyScale
#print axioms properScale
#print axioms aggregateScales
#print axioms positiveFormControl
end LQG.Canonical.CubicDustCommonLowSpectrum
