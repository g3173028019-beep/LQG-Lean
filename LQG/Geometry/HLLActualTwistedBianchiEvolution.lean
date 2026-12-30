import LQG.Geometry.HLLActualGlobalTwistHolonomy

/-! The actual homogeneous twisted material sector has
an exact dust/shear/scalar volume first integral. Its
positive-metric matrix evolution gives conserved real
twist momentum and the generalized Kasner powers. -/
namespace LQG.Geometry.HLLActualTwistedBianchiEvolution
open Lean.Grind

def quadraticVolume (V0 w0 κ M t : Rat) : Rat :=
  V0+w0*t+3*κ*M*t^2/8

def quadraticVelocity (w0 κ M t : Rat) : Rat :=
  w0+3*κ*M*t/4

theorem actualVolumeFirstIntegral (V0 w0 κ M shearSq P t : Rat)
    (h : w0^2=3*κ*M*V0/2+3*shearSq/2+3*κ*P^2/4) :
    (quadraticVelocity w0 κ M t)^2 =
      3*κ*M*(quadraticVolume V0 w0 κ M t)/2+
        3*shearSq/2+3*κ*P^2/4 := by
  unfold quadraticVelocity quadraticVolume
  grind

theorem positiveFutureVolume (V0 w0 κ M t : Rat)
    (h0 : 0<V0) (hw : 0≤w0) (hk : 0≤κ) (hm : 0≤M)
    (ht : 0≤t) : 0<quadraticVolume V0 w0 κ M t := by
  unfold quadraticVolume
  have h1 := Rat.mul_nonneg hw ht
  have h2 := Rat.mul_nonneg ht ht
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0:Rat)≤3) hk) hm
  have h4 := Rat.mul_nonneg h3 h2
  grind

theorem positiveFutureExpansion (w0 κ M t : Rat)
    (hw : 0<w0) (hk : 0≤κ) (hm : 0≤M) (ht : 0≤t) :
    0<quadraticVelocity w0 κ M t := by
  unfold quadraticVelocity
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by grind : (0:Rat)≤3) hk) hm) ht
  grind

/-- Real trace and shear constraint, with homogeneous massless scalar
momentum P and dust mass M. -/
theorem signedInitialConstraint (V theta trS2 κ M P : Rat)
    (hv : V≠0)
    (h : 2*theta^2/3-trS2=κ*(M/V+P^2/(2*V^2))) :
    (V*theta)^2=3*κ*M*V/2+3*(V^2*trS2)/2+3*κ*P^2/4 := by
  grind

theorem scalarStiffPressureCancelsVolume (κ M V P : Rat)
    (hv : V≠0) :
    3*κ*V/4*((M/V+P^2/(2*V^2))-P^2/(2*V^2))=3*κ*M/4 := by
  grind

theorem trueTorusMetricSchur (c d a : Rat) (hc : c≠0)
    (h : c^2-d^2=1) :
    a^2*c-(a^2*d)^2/(a^2*c)=a^2/c := by
  by_cases ha : a=0
  · grind
  · grind

theorem homogeneousTwistCanonicalMomentum (a r κ s : Rat)
    (ha : a≠0) (hr : r≠0) (hk : κ≠0) :
    (a^2*r)^2/(κ*(a/r))*r*(2*s/(a^3*r^4))=2*s/κ := by
  grind

theorem shearEigenPowerSum (s1 s2 s3 d : Rat) (_hd : d≠0)
    (ht : s1+s2+s3=0) :
    (1/3+s1/d)+(1/3+s2/d)+(1/3+s3/d)=1 := by
  grind

theorem scalarKasnerSquareLaw (s1 s2 s3 d κ P : Rat)
    (hd : d≠0)
    (ht : s1+s2+s3=0)
    (hc : d^2=3*(s1^2+s2^2+s3^2)/2+3*κ*P^2/4) :
    (1/3+s1/d)^2+(1/3+s2/d)^2+(1/3+s3/d)^2+
      κ/2*(P/d)^2=1 := by
  grind

theorem isotropicDustLateTimeRatio (M κ : Rat)
    (hm : M≠0) (hk : κ≠0) :
    (3*κ*M/4)/(3*κ*M/8)=2 := by
  grind

end LQG.Geometry.HLLActualTwistedBianchiEvolution
