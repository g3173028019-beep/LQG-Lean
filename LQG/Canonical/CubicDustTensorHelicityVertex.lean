import Std

namespace LQG.Canonical.CubicDustTensorHelicityVertex

/-- Paired contractions of the four surviving terms of the spatial
mixed-Ricci symbol, after exact TT projection. c=cos(theta/2). -/
def rPP (c : Rat) :=
  let d := 1-c^2
  4*c^2*d*(2*c^2-1)-4*c^2*d*(c^2+1)-d*(2*c^4-2*c^2+1)-4*c^4*d
def rXX (c : Rat) :=
  let d := 1-c^2
  4*c^2*d-d*(2*c^2-1)+4*c^2*d
def rPX (c : Rat) :=
  let d := 1-c^2
  (-4*c*d^2-4*c^3*d-4*c^3*d)

/-- Direct log-metric exponential term, crossed-connection product
and inverse-metric Ricci term cancel, for unequal incident magnitudes
as well. K^2=k^2+l^2+2kl. -/
theorem mixedCancellation (k2 l2 kl : Rat) :
    (k2+l2+2*kl)/4-kl/2-(k2+l2)/4=0 := by grind

theorem cartesian (c : Rat) :
    -rPP c/2=(1-c^2)*(2*c^4+6*c^2+1)/2 ∧
    -rXX c/2= -(1-c^2)*(6*c^2+1)/2 ∧
    -rPX c/2=2*c*(1-c^2)*(c^2+1) := by
  unfold rPP rXX rPX
  grind

/-- The real part of a co-helicity input gives (Gpp-Gxx)/2,
its imaginary cross polarization gives Gpx. After stripping the
common outgoing 1/sqrt(2), the amplitudes factor with no division. -/
theorem helicities (c : Rat) :
    (rXX c-rPP c)/4-rPX c/2=(1-c^2)*(1+c)^4/2 ∧
    (rXX c-rPP c)/4+rPX c/2=(1-c^2)*(1-c)^4/2 := by
  unfold rPP rXX rPX
  grind

/-- The apparent resonant denominator is removed by a true angular
null factor: 4-rho² with rho=2c. -/
theorem detuning (c : Rat) : 4-(2*c)^2=4*(1-c^2) := by grind

theorem detuningAge (c age : Rat) :
    (1-c^2)*age=(1+c)*((2-2*c)*age)/2 := by grind

/-- At perpendicular directions c²=1/2, the generic real polarizations
recover the independently index-enumerated outgoing source 9/8. -/
theorem perpendicular (c : Rat) (hc : c*c=1/2) :
    -rPP c/2=9/8 := by
  have h := (cartesian c).1
  have he : c^2=1/2 := by grind
  calc
    _=(1-c^2)*(2*(c^2)^2+6*c^2+1)/2 := by grind
    _=_ := by rw [he]; grind

end LQG.Canonical.CubicDustTensorHelicityVertex
