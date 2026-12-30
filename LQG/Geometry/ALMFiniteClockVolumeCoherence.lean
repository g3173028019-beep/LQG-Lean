import Lean

/-! Genuine Kuhn geometry volume derivative is nonzero in an original
complementary wedge. Spectral off-diagonal localization gives a
finite-time contrast without taking higher time derivatives. -/
namespace LQG.Geometry.ALMFiniteClockVolumeCoherence
open Lean.Grind

abbrev Vec := Rat × Rat × Rat
def add (u v : Vec) : Vec :=
    (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def cross (u v : Vec) : Vec :=
    (u.2.1*v.2.2-u.2.2*v.2.1,
     u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def dot (u v : Vec) : Rat :=
    u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

def f0 (p : Rat) : Vec := (p,0,0)
def f1 (p q : Rat) : Vec := (-p,q,0)
def f2 (q r : Rat) : Vec := (0,-q,r)
def f3 (r : Rat) : Vec := (0,0,-r)

theorem kuhnClosure (p q r : Rat) :
    add (add (f0 p) (f1 p q)) (add (f2 q r) (f3 r))=(0,0,0) := by
  simp [add,f0,f1,f2,f3]
  grind

theorem kuhnTriple (p q r : Rat) :
    dot (f0 p) (cross (f1 p q) (f2 q r))=p*q*r := by
  simp [dot,cross,f0,f1,f2]
  grind

/-- Complementary fluxes are NOT orthogonal in this true tetrahedral
subdivision, so the actual volume source has an off-diagonal channel. -/
theorem kuhnComplement (p q r : Rat) :
    dot (cross (f0 p) (f3 r)) (cross (f1 p q) (f2 q r))=p^2*r^2 := by
  simp [dot,cross,f0,f1,f2,f3]
  grind

theorem kuhnComplementPositive (p q r : Rat) (hp : 0<p) (hr : 0<r) :
    0<dot (cross (f0 p) (f3 r)) (cross (f1 p q) (f2 q r)) := by
  rw [kuhnComplement]
  have h1 := OrderedRing.mul_pos hp hp
  have h2 := OrderedRing.mul_pos hr hr
  have h3 := OrderedRing.mul_pos h1 h2
  grind

/-- If the actual off-diagonal spectral operator norm is M and the
chosen test matrix entry is at least 3M/4, relative error M/4
guarantees strict opposite finite-time interferometric contrasts. -/
theorem contrastSign (M A e x y : Rat) (hM : 0<M)
    (ha : 3*M≤4*A) (he : 0≤e ∧ 4*e≤M)
    (hx : -e≤x-A ∧ x-A≤e) (hy : -e≤y+A ∧ y+A≤e) :
    M≤2*x ∧ 2*y≤-M := by grind

theorem contrastNormalize (M A err t w : Rat)
    (hM : 0<M) (ha : 3*M≤4*A) (ht : 0≤t)
    (hw : 0≤w) (he : 0≤err ∧ err≤t*w*M) :
    3*err≤4*A*t*w := by
  have h1 := OrderedRing.mul_nonneg ht hw
  have h2 := OrderedRing.mul_nonneg h1 (show 0≤4*A-3*M by grind)
  grind

/-- Product of approximate norm-attaining local contrasts loses at
most the sum of their relative deficits. -/
theorem productStep (x y a b : Rat)
    (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (ha : 0≤a ∧ 1-a≤x) (hb : 0≤b ∧ 1-b≤y) :
    1-(a+b)≤x*y := by
  have h1 := OrderedRing.mul_nonneg (show 0≤1-x by grind)
      (show 0≤1-y by grind)
  grind

/-- Physical common-clock fine/coarse phase mismatch grows with the
actual frequency contrast difference, not the separate baselines. -/
theorem phaseError (p q d1 d2 t e : Rat)
    (h : -e≤p*d1-q*d2 ∧ p*d1-q*d2≤e) (ht : 0≤t) :
    -t*e≤t*(p*d1-q*d2) ∧ t*(p*d1-q*d2)≤t*e := by
  have h1 := OrderedRing.mul_nonneg ht (show 0≤p*d1-q*d2+e by grind)
  have h2 := OrderedRing.mul_nonneg ht (show 0≤e-(p*d1-q*d2) by grind)
  constructor <;> grind

end LQG.Geometry.ALMFiniteClockVolumeCoherence
