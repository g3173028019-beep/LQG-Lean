import Std

/-! Mesh-normalized actual signed constraint master for the direct
radiative vacuum family. The nonzero leading coefficient distinguishes
true vacuum recovery from the automatic unweighted mesh suppression.
The analytic spectral proof is in the accompanying note. -/
namespace LQG.Canonical.CubicDustRadiativeMasterWindow

/-- One physical cell has actual signed residual of order μ⁵, and
its norm squares need the inverse coordinate cell-volume weight. -/
theorem vacuumCellWeight (mu c v cell : Rat) (m : mu≠0)
    (h : cell*mu^3=(mu^5*c)^2+(mu^5*v)^2) :
    cell=mu^7*(c^2+v^2) := by grind

/-- Fixed total coordinate volume, μ³N=1, converts μ⁷ per cell
into the nontrivial μ⁴ total residual scale. -/
theorem globalVacuumScale (mu n c v total : Rat)
    (mesh : n*mu^3=1) (h : total=n*mu^7*(c^2+v^2)) :
    total=mu^4*(c^2+v^2) := by grind

/-- For nonvacuum scalar density of order one, the same normalization
retains the continuum master rather than sending it to zero. -/
theorem globalMatterScale (mu n c v total : Rat)
    (mesh : n*mu^3=1) (h : total=n*mu^3*(c^2+v^2)) :
    total=c^2+v^2 := by grind

/-- A strictly positive direct vacuum reserve leaves a uniform
positive leading master value even when the physical mass tends to zero. -/
theorem positiveCoefficient (c c0 d : Rat)
    (c0p : 0<c0) (reserve : c0/2≤c) : c0^2/4≤c^2+d^2 := by
  have pos : 0≤c-c0/2 := by grind
  have hp : 0≤c+c0/2 := by grind
  have z := Rat.mul_nonneg pos hp
  have dd : 0≤d*d := by
    by_cases hd : 0≤d
    · exact Rat.mul_nonneg hd hd
    · have hm : 0≤ -d := by grind
      have e:=Rat.mul_nonneg hm hm
      grind
  grind

/-- A positive master window centered at μ⁴m can have μ⁵ width
without touching its complete exact kernel. -/
theorem positiveMasterBand (mu m e : Rat) (mp : 0<mu)
    (h : mu<m) (ee : e=mu^4*m) : 0<e-mu^5 := by
  have a:=Rat.mul_pos mp mp
  have b:=Rat.mul_pos a a
  have c:=Rat.mul_pos b (show 0<m-mu by grind)
  grind

/-- Squared spectral tail bound for absolute μ⁷ norm accuracy
and positive relative window μ⁵, normalized by the actual band gap. -/
theorem spectralAccuracy (mu tail : Rat) (m : mu≠0)
    (h : mu^10*tail≤mu^14) : tail≤mu^4 := by
  have mp : 0<mu^10 := by
    by_cases hmu : 0<mu
    · have a:=Rat.mul_pos hmu hmu
      have b:=Rat.mul_pos a a
      have c:=Rat.mul_pos b b
      have d:=Rat.mul_pos c a
      grind
    · have hp : 0< -mu := by grind
      have a:=Rat.mul_pos hp hp
      have b:=Rat.mul_pos a a
      have c:=Rat.mul_pos b b
      have d:=Rat.mul_pos c a
      grind
  by_cases bad : mu^4<tail
  · have b:=Rat.mul_pos mp (show 0<tail-mu^4 by grind)
    grind
  · grind

#print axioms vacuumCellWeight
#print axioms globalVacuumScale
#print axioms globalMatterScale
#print axioms positiveCoefficient
#print axioms positiveMasterBand
#print axioms spectralAccuracy
end LQG.Canonical.CubicDustRadiativeMasterWindow
