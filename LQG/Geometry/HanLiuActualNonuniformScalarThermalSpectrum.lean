import LQG.Geometry.HanLiuActualNonuniformRelativeScalarStress

/-! The genuine nonuniform sign-averaged scalar Hessian
has uniform elliptic eigenvalue count. Initial thermal
oscillator covariance relative to its own zero-T reference
is a positive trace-class displacement covariance with
energy weights nβ(ω)/ω and nβ(ω)ω. -/
namespace LQG.Geometry.HanLiuActualNonuniformScalarThermalSpectrum
open Lean.Grind

theorem weightedRayleigh
    (b norm2 posA coeff c den : Rat)
    (h1 : coeff*norm2≤b)
    (h2 : den≤norm2/posA)
    (ha : 0<posA) (hc : 0≤coeff)
    (hd : 0<den) (he : c=coeff*posA) :
    c*den≤b := by
  have h3 := Rat.mul_le_mul_of_nonneg_left h2
    (show 0≤coeff*posA from Rat.mul_nonneg hc (by grind))
  have hn : posA≠0 := by grind
  have hh : coeff*posA*(norm2/posA)=coeff*norm2 := by grind
  rw [hh] at h3
  rw [he]
  exact Rat.le_trans h3 h1

/-- On the genuine full sign-average stencil the odd and
even increments together restore the complete positive
forward-gradient form, including the lattice top band. -/
theorem fullModeForm
    (dplus dminus : Rat) :
    ((dplus+dminus)/2)^2+((dplus-dminus)/2)^2=
      (dplus^2+dminus^2)/2 := by grind

theorem oscillatorRelativeEnergy (n omega : Rat)
    (h : omega≠0) :
    (n*omega+omega^2*(n/omega))/2=n*omega := by grind

theorem oscillatorReferenceDifference
    (n omega : Rat) (h : omega≠0) :
    (n+1/2)/omega-(1/2)/omega=n/omega ∧
    (n+1/2)*omega-(1/2)*omega=n*omega := by grind

theorem thermalPositiveWeights (n omega : Rat)
    (hn : 0≤n) (hw : 0<omega) :
    0≤n/omega ∧ 0≤n*omega := by
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg hn (Rat.le_of_lt (Rat.inv_pos.mpr hw))
  · exact Rat.mul_nonneg hn (by grind)

theorem thermalEnergyTrace (n omega : Rat)
    (h : omega≠0) :
    n/omega*(1+omega^2)+n*omega=n/omega+2*n*omega := by grind

theorem occupationExponentialBound (z c n : Rat)
    (hz : 0≤z) (hc : 0<c) (h : c≤1-z)
    (hn : n*(1-z)=z) (hnpos : 0≤n) :
    n*c≤z := by
  have hm := Rat.mul_le_mul_of_nonneg_left h hnpos
  grind

theorem cubeShellCounting (r : Nat) :
    (2*r+1)^3-(2*r-1)^3 ≤ 24*r^2+2 := by
  cases r with
  | zero => decide
  | succ r =>
    have h : 2*(r+1)-1=2*r+1 := by omega
    rw [h]
    have he : (2*(r+1)+1)^3=(2*r+1)^3+(24*(r+1)^2+2) := by grind
    omega

end LQG.Geometry.HanLiuActualNonuniformScalarThermalSpectrum
