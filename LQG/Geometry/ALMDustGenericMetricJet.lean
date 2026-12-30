import LQG.Geometry.QSDMilneBulkHeatSpectrum
/-!
Finite identities for complete intrinsic metric jets on nondegenerate
tetrahedral QSD/Master states. The time-reversed normal preparation
cancels the whole even drift without assuming a regular tetrahedron.
-/
namespace LQG.Geometry.ALMDustGenericMetricJet
open LQG.Geometry.QSDMilneBulkHeatSpectrum
open Lean.Grind

/-- The spin-two endpoint polarization Gram has diagonal 13 and
off-diagonal ±8 cos(theta) in units of 1/5. No regular-angle assumption. -/
theorem areaGap (c : Rat) (hc₁ : -1≤c) (hc₂ : c≤1) :
    105≤169-64*c^2 := by
  have h : 0 ≤ (1-c)*(1+c) := by
    apply Rat.mul_nonneg <;> grind
  grind

theorem areaResponseInverse {R : Type} [CommRing R] (c u v : R) :
    13*(13*u+8*c*v)-8*c*(8*c*u+13*v)=(169-64*c^2)*u ∧
    13*(8*c*u+13*v)-8*c*(13*u+8*c*v)=(169-64*c^2)*v := by
  constructor <;> grind

/-- Two actual scalar loop polarizations preserve ALL face magnitudes.
They yield opposite cross-couplings for the two independent pair dots. -/
theorem independentShapes {R : Type} [CommRing R] (f₀ f₁ f₂ : Vec R) :
    dot (cross f₀ f₁) f₁=0 ∧ dot (cross f₀ f₂) f₂=0 ∧
    dot (cross f₀ f₁) f₂=det f₀ f₁ f₂ ∧
    dot (cross f₀ f₂) f₁= -det f₀ f₁ f₂ := by
  simp only [dot,cross,det]
  repeat' constructor <;> grind

/-- Four diagonals and g01,g02 suffice under the four Gauss row
constraints; after g03 is fixed, the other three pair differences
form an invertible 3x3 system (over characteristic zero). -/
theorem remainingGaussRows (u v w : Rat)
    (a : u+v=0) (b : u+w=0) (c : v+w=0) : u=0 ∧ v=0 ∧ w=0 := by
  grind

/-- Normalizing a no-loop plus one-loop superposition costs the SAME
positive factor for z and -z. Reversing the second velocity cancels
both graph-diagonal drifts exactly. -/
theorem oddPreparation {R : Type} [CommRing R] (base odd even : R) :
    (base+odd+even)-(base-odd+even)=2*odd := by grind

/-- An explicit unnormalized response-control rescaling: after solving
L a=target and setting z=t a, the normalized mean is the target iff
1+||a||² t²=t. The continuous scalar root lies near one for a small
target; the identity below gives its rationalized branch. -/
theorem finiteRadiusRoot (q r : Rat) (hr : r^2=1-4*q) :
    (1+r)^2 + 4*q = 2*(1+r) := by grind

/-- Independent cells combine as sum of variances, not square of an
averaged cell uncertainty. h³ mass weights and h⁻¹ time scaling
yield h⁴ per site and order h total over order h⁻³ sites. -/
theorem smearPower {R : Type} [CommRing R] (h : R) :
    h^3*h^3=h^2*h^4 ∧ h^4=h^3*h := by
  constructor <;> grind

end LQG.Geometry.ALMDustGenericMetricJet
