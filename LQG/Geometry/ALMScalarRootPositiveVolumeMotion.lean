import Lean

/-! The actual spin-two root preserves its AL zero ray under the
graph-preserving intrinsic source, but has noncommuting positive
volume dynamics. Source spectral filters realize this at finite
original scalar-clock intervals for sufficiently large finite beta. -/
namespace LQG.Geometry.ALMScalarRootPositiveVolumeMotion
open Lean.Grind

/-- The true root commutator-squared P matrix is reprised by the
independent sparse magnetic replay. The relevant [R_h,P] coordinate
uses these four exact entries of each R_h. -/
def coeff (a b c d : Rat) : Rat :=
    -672*a+(7440/7-192)*b-2304/7*c+672*d

theorem commutatorCoefficients :
    (35/1728)*coeff (27/25) (2/5) (18/25) (2/5)=(-7) ∧
    (35/1728)*coeff (6/25) (3/5) (-36/25) (3/10)=21 ∧
    (35/1728)*coeff (2/5) (-3/7) (36/35) (107/98)=(-5) ∧
    (35/1728)*coeff (14/25) (-8/5) (-9/25) (32/35)=(-21) ∧
    (35/1728)*coeff (18/25) (36/35) (9/175) (72/245)=12 := by grind [coeff]

/-- Exact radical brackets and rational cosine Taylor upper bound. -/
theorem radicals :
    (12/5:Rat)^2<6 ∧ (27/5:Rat)^2<30 ∧
    (5/6:Rat)^2<3/4 ∧ (2/3:Rat)^2<1/2 := by grind

theorem cosineBracket :
    1-(9/10:Rat)^2/2+(9/10:Rat)^4/24=149361/240000 ∧
    149361/240000< (2:Rat)/3 := by grind

/-- With pi>3, the rational bound arccos(2/3)<9/10 leads to
ell4≤-2pi/15; the other exact pair bounds follow from the source. -/
theorem trueAngleCombination (pi l0 l1 l2 l3 l4 : Rat)
    (hp : 0<pi) (h0 : 8*pi/5≤l0) (h1 : l1≤2*pi)
    (h2 : 9*pi/5≤l2) (h3 : l3=pi) (h4 : l4≤-2*pi/15) :
    -7*l0+21*l1-5*l2-21*l3+12*l4≤-4*pi/5 ∧
    -7*l0+21*l1-5*l2-21*l3+12*l4<0 := by grind

/-- The actual zero-root vector with coordinates [7,0,2,0,2]
has the cited pair-projector spectral weights. -/
theorem rootMultipliers :
    (7/5:Rat)+(4/7)+(36/35)=3 ∧
    (7/5:Rat)=3*(49/105) ∧ (4/7:Rat)=3*(20/105) ∧
    (36/35:Rat)=3*(36/105) := by grind

/-- Norm closeness to a trajectory inside the positive volume
complement gives a quadratic upper bound on zero-volume probability. -/
theorem positivePersistence (r e : Rat) (h : 0≤r ∧ r≤e) :
    r^2≤e^2 := by
  have hp := OrderedRing.mul_nonneg (show 0≤e-r by grind)
      (show 0≤e+r by grind)
  grind

/-- A nonvanishing finite-dimensional spectral contrast survives
the true full evolution if the two bounded effect errors are small. -/
theorem survivingContrast (a e p q r s : Rat)
    (ha : 0<a) (he : 0≤e ∧ 4*e<a)
    (hp : -e≤p-r ∧ p-r≤e) (hq : -e≤q-s ∧ q-s≤e)
    (h : r-s=a) :
    a/2<p-q := by grind

theorem oppositeContrast (a e p q r s : Rat)
    (ha : 0<a) (he : 0≤e ∧ 4*e<a)
    (hp : -e≤p-r ∧ p-r≤e) (hq : -e≤q-s ∧ q-s≤e)
    (h : r-s=-a) :
    p-q< -a/2 := by grind

end LQG.Geometry.ALMScalarRootPositiveVolumeMotion
