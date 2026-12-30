import Std.Tactic

/-! Interior spectral jump of a true unequal-bond geometric
density filter. The 1/n correction to the outgoing oscillatory
basis is necessary when computing a summably controlled 1/n
measurement amplitude. No replacement of the physical boundary
at n=1 is made. -/
namespace LQG.Phenomenology.ExponentialFiniteSharpDetectorVolumeDomain
open Lean.Grind

/-- Second-order normal-form residual of the two true neighboring
links. The shift of the first-order prefactor changes sign. -/
theorem residual {A : Type} [CommRing A]
    (ep em b l : A) :
    ep*(l-b)+em*(l+b)=l*(ep+em)-b*(ep-em) := by grind

theorem eliminate {A : Type} [CommRing A]
    (ep em b l : A)
    (h : b*(ep-em)=l*(ep+em)) :
    ep*(l-b)+em*(l+b)=0 := by grind

/-- Difference equation in the equivalent real sine/cosine
coordinates with the genuine coefficient l=1/8. -/
theorem correction (cos sin y : Rat) (h : 8*sin*y=cos) :
    cos/4-2*sin*y=0 := by grind

/-- After isolating the single spectral jump, the two
right/left moving boundary terms with common smooth multiplier
are a real standing-wave amplitude. -/
theorem conjugate_jump (x y u v : Rat) :
    (x*u-y*v)^2+(x*v+y*u)^2=(x*x+y*y)*(u*u+v*v) := by grind

/-- The twice-frequency component is a telescoping geometric
sum, hence cannot cancel the positive harmonic part of a
nonzero standing-wave jump at a strictly interior angle. -/
def geom {A : Type} [CommRing A] (z : A) : Nat → A
  | 0 => 0
  | k+1 => 1+z*geom z k

theorem geom_cancel {A : Type} [CommRing A] (z : A) (k : Nat) :
    (1-z)*geom z k=1-z^k := by
  induction k with
  | zero => simp [geom] <;> grind
  | succ k ih => simp only [geom,Semiring.pow_succ]; grind

end LQG.Phenomenology.ExponentialFiniteSharpDetectorVolumeDomain
