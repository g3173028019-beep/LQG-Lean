import Lean
/-! Periodic pure oriented Kasner preparation: elementary vacuum,
dual-center, parity and quadrature certificates. -/
namespace LQG.Geometry.ALMDustPureKasnerTwistJet
open Lean.Grind

theorem nonflatKasner :
    (-1/3:Rat)+2/3+2/3=1 ∧
    (-1/3:Rat)^2+(2/3:Rat)^2+(2/3:Rat)^2=1 ∧
    ((-1/3:Rat)+2/3+2/3)^2-
      ((-1/3:Rat)^2+(2/3:Rat)^2+(2/3:Rat)^2)=0 ∧
    (-1/3:Rat)*(2/3)≠0 := by decide +kernel

def signCorner {R : Type} [CommRing R] (b : Bool) : R := if b then 1 else -1

/-- Even for an indefinite diagonal K the center of a coordinate cube
is equidistant in the K-quadratic form from every corner. Thus all six
monotone tetra have one shared center, and only inter-cube connections
carry the leading extrinsic twist. -/
theorem commonCenter {R : Type} [CommRing R] (kx ky kz : R) (a b c : Bool) :
    kx*(signCorner a : R)^2+ky*(signCorner b : R)^2+kz*(signCorner c : R)^2
      =kx+ky+kz := by
  cases a <;> cases b <;> cases c <;> simp only [signCorner,if_true,if_false] <;> grind

/-- Opposite displacement and outward-normal signs cancel in the
signed axial projection across the opposite-oriented link. -/
theorem signedAxis {R : Type} [CommRing R] (p h beta : R) :
    (-1)*(beta*p*(-h))=beta*p*h ∧ (1:R)*(beta*p*h)=beta*p*h := by
  constructor <;> grind

/-- The spatial Kasner coordinate metric has derivative 2 p_a in each
orthonormal direction. A trace of 2 yields unit volume rate at τ=1. -/
theorem metricVolumeJet (p q r : Rat) (h : p+q+r=1) :
    (2*p+2*q+2*r)/2=1 := by grind

/-- One mirror pair has a large opposite leading intrinsic drift and
a common controlled velocity. A constant test removes the former
exactly; a generally varying test weighs only its signed difference. -/
theorem mirrorJet {R : Type} [CommRing R] (f g b h x y : R) :
    f*(b+h*x)+g*(-b+h*y)=b*(f-g)+h*(f*x+g*y) := by grind

/-- Centered sampling of a periodic derivative has zero continuum
integral. The algebraic cyclic finite-difference version is exact. -/
theorem periodicDifferences (head : Rat) (tail : List Rat) :
    (tail++[head]).sum-(head::tail).sum=0 := by
  simp only [List.sum_append,List.sum_cons,List.sum_nil]
  grind

/-- For inversion a→-a, b→-b the two-tensor metric pairing is EVEN,
while any pseudoscalar triple is ODD and the actual surrounding germ
orientation also changes sign, keeping the oriented grasp sign. -/
theorem pairAndOrientedCubic {R : Type} [CommRing R] (a b c e : R) :
    (-a)*(-b)=a*b ∧ (-e)*((-a)*(-b)*(-c))=e*(a*b*c) := by
  constructor <;> grind

end LQG.Geometry.ALMDustPureKasnerTwistJet
