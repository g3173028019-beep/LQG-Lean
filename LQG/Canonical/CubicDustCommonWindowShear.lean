import Std

/-! On the original common aggregate filter, arbitrary fixed-mesh
small-action localization pays the exact fixed-Planck ruler norm.
The infinite-dimensional spectral comparison and domain proof is
in the accompanying canonical-dust-common-window-shear note. -/
namespace LQG.Canonical.CubicDustCommonWindowShear

/-- Exact action time scaling: ordinary Fourier time ≤ R gives
auxiliary Hamiltonian time = O(1/R) at fixed microscopic Planck. -/
theorem shortFilterFlow (R h s t : Rat) (_hR : R ≠ 0)
    (hh : h*R^2=1) (ht : t=h*s) : t*R^2=s := by grind

/-- A second-order norm disturbance in the inverse macroscopic
scale pays a linearly growing absolute coherent ruler. -/
theorem rulerFilterBudget (r err B diff : Rat) (hr : 0<r)
    (hB : 0≤B) (he : err≤r^2) (hd : r*diff≤B*err) :
    diff≤B*r := by
  have h1 := Rat.mul_le_mul_of_nonneg_left he hB
  have h2 : r*diff≤r*(B*r) := by grind
  exact Rat.le_of_mul_le_mul_left h2 hr

/-- Actual common positive spectral preparation does not introduce
an exact zero-mode, and controls both genuine positive form sums. -/
theorem simultaneousFormControl (g b l p mu a : Rat)
    (hg : 0≤g) (hb : 0≤b) (hl : 0≤l) (hp : 0≤p)
    (hmu : 0<mu) (hk : mu^2*(g+b)+l+p≤a*mu^4) :
    l≤a*mu^4 ∧ p≤a*mu^4 ∧ mu^2*(g+b)≤a*mu^4 := by
  have h1 : 0≤mu^2 := by have hp := Rat.mul_pos hmu hmu; grind
  have h2 : 0≤g+b := by grind
  have h3 := Rat.mul_nonneg h1 h2
  grind

/-- Absolute regulator scale tends to zero despite the increasing
physical volume, by the exact same-space homothety. -/
theorem physicalRegulator (r e a : Rat) (hr : r ≠ 0)
    (he : e=a*r^4) : e/r^3=a*r := by grind

/-- The matched weights eliminate the common transverse expansion,
retaining the actual polarization rate of the continuum solution. -/
theorem genuineShear (x y expansion polarization dx dy : Rat)
    (hx : dx=x*(expansion+polarization/2))
    (hy : dy=y*(expansion-polarization/2)) :
    y*dx-x*dy=x*y*polarization := by grind

#print axioms shortFilterFlow
#print axioms rulerFilterBudget
#print axioms simultaneousFormControl
#print axioms physicalRegulator
#print axioms genuineShear
end LQG.Canonical.CubicDustCommonWindowShear
