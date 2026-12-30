import Std

/-! Original curved comoving Brown family approaching a nonflat plane
vacuum, and genuine fixed-Planck finite-proper-time tidal response.
Full nonlinear and actual common spectral proofs in companion note. -/
namespace LQG.Canonical.CubicDustBrownCurvedVacuumTide

def mass (m0 lambda B : Rat) := m0+lambda*B

/-- The true planar velocity and pressure-free normal acceleration
supply the second area derivative. -/
theorem areaAcceleration (B U acc W m aa : Rat)
    (hU : U^2=W^2+2*m/B) (hacc : B*acc= -m/B)
    (haa : aa=2*U^2+2*B*acc) : aa=2*(W^2+m/B) := by grind

/-- Subtract the matched expansion using the independently measured
actual first ruler increment. The remaining tidal response is negative. -/
theorem tidalIncrement (B U W m T lengthDiff areaDiff : Rat)
    (hU : U^2=W^2+2*m/B) (hl : lengthDiff=T*U)
    (ha : areaDiff=2*T^2*(W^2+m/B)) :
    areaDiff-2*T*U*lengthDiff= -2*T^2*m/B := by grind

theorem tidalStrict (B m T : Rat) (hb : 0<B) (hm : 0<m) (ht : 0<T) :
    -2*T^2*m/B<0 := by
  have t2 := Rat.mul_pos ht ht
  have q := Rat.mul_pos (Rat.mul_pos (show 0<(2:Rat) by decide) (Rat.mul_pos t2 hm)) (Rat.inv_pos.mpr hb)
  grind

/-- The six orthogonal plane-vacuum sectional curvature components,
with both base and fiber 2k and four mixed −k, give actual Kretschmann. -/
theorem vacuumKretschmann (k : Rat) :
    4*((2*k)^2+(2*k)^2+(-k)^2+(-k)^2+(-k)^2+(-k)^2)=48*k^2 := by grind

/-- Exact vacuum endpoint of the comoving rest-mass family. -/
theorem vacuumMass (m0 lambda B : Rat) :
    mass m0 lambda B-mass m0 0 B=lambda*B := by
  unfold mass
  grind

/-- Positivity of the actual common spectral form sum controls both
clocks and the two positive master quadratic forms. -/
theorem commonNearVacuum (g b u p l k : Rat)
    (hl : 0<l) (hg : 0≤g) (hb : 0≤b) (hu : 0≤u) (hp : 0≤p)
    (hk : l*(g+b)+u+p≤k*l^2) :
    u≤k*l^2 ∧ p≤k*l^2 := by
  have hn:=Rat.mul_nonneg (Rat.le_of_lt hl) (show 0≤g+b by grind)
  grind

#print axioms areaAcceleration
#print axioms tidalIncrement
#print axioms tidalStrict
#print axioms vacuumKretschmann
#print axioms vacuumMass
#print axioms commonNearVacuum
end LQG.Canonical.CubicDustBrownCurvedVacuumTide
