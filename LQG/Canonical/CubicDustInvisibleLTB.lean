import Std

namespace LQG.Canonical.CubicDustInvisibleLTB

/-- Marginally bound comoving dust: k(r)^2 r^3=2M(r), w=r k',
z^3=1−3kτ/2, U=z^3, R=r z² and R'=(U−τw)/z. This
identity uses the genuine spatial volume, not a surrogate cubical weight. -/
theorem radialVolume (r z U t w R Rp : Rat)
    (hu : U = z*z*z) (hr : R = r*z*z) (hd : z*Rp = U-t*w) :
    R*R*Rp = r*r*U*(U-t*w) := by grind

/-- The cleared Einstein scalar computed from the radial and transverse
eigenvalues of K. β-independent, since this is an exact GR matter solution.
With b=−k/U and c=−((k+w)U+kτw/2)/(U(U−τw)), this is the identity
(b²+2bc)R²R'=(2M)' transporting the comoving rest mass. -/
theorem einsteinDustMass (k w U t : Rat) :
    k*k*(U-t*w) + 2*k*((k+w)*U+k*t*w/2) = (3*k*k+2*k*w)*U := by grind

/-- A nonincreasing mean density is sufficient even though the depleted
shell's local density rises again. In the regular interval R' cannot vanish. -/
theorem shellSeparation (U t w : Rat) (hu : 0 < U) (ht : 0 ≤ t)
    (hw : w ≤ 0) : 0 < U-t*w := by
  have nonneg := Rat.mul_nonneg ht (show 0 ≤ -w by grind)
  grind

/-- d(2M)/dr divided by r² equals 3k²+2kw, while Rdot'(0)/b(0)
equals 1+w/k. Positive rest density and decreasing average control BOTH
initial K eigenvalues, including the sign-changing radial one. -/
theorem radialVelocityBounds (k w : Rat) (kw : -3*k ≤ 2*w) (hw : w ≤ 0) :
    -k/2 ≤ k+w ∧ k+w ≤ k := by grind

/-- The future outgoing and ingoing expansions have signs z−kr and
−z−kr. At the zero of the first the remaining proper time is exactly
(2/3)(2M), not a lattice-time surrogate. -/
theorem horizonLead (k r ts th : Rat) (hk : k ≠ 0)
    (last : 3*k*ts = 2) (atHorizon : 2*(k*r)^3 = 2-3*k*th) :
    ts-th = 2*(k*k*r*r*r)/3 := by grind

/-- An explicit pair of all-rational shell readings at one and the same
dust time: first k=1, then unperturbed k=1352/4095. Both cores began
with radius 1/8 and positive outward expansion; only the first traps. -/
theorem sameProperTime :
    let t : Rat := 1365/2048
    let r : Rat := 1/8
    let k₀ : Rat := 1352/4095
    let z₁ : Rat := 1/16
    let z₀ : Rat := 7/8
    2*z₁^3 = 2-3*t ∧ 2*z₀^3 = 2-3*k₀*t ∧
      0 < 1-r ∧ 0 < 1-k₀*r ∧ z₁-r < 0 ∧ -z₁-r < 0 ∧ 0 < z₀-k₀*r := by
  decide +kernel

end LQG.Canonical.CubicDustInvisibleLTB
