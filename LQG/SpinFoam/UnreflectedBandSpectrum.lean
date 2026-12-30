import Lean
namespace LQG.SpinFoam.UnreflectedBandSpectrum
open Lean.Grind
variable {R : Type} [CommRing R]

/-- A reflected wedge, the possibly reversed common h line is the
    only local swap when both cap stars use the same link orders. -/
theorem skewFlip {a b c d : R} : a*d-b*c= -(c*b-d*a) := by grind only

/-- Summing the cap Gauss parities over the actual closed link charges
    each slice edge twice, so the common flipped h sign is even. -/
theorem outerSumEven {h s m : Int} (hs : h+2*m=2*s) :
    ∃ k : Int, h=2*k := by exact ⟨s-m, by omega⟩

/-- Unreflected two-band identity gluing: the off-diagonal Wilson
    component is not part of the disconnected vacuum square. -/
theorem vacuumReturnDifference (v w rest : R) :
    (v*v+w*w+rest)-v^2=w^2+rest := by grind only

/-- Two-strip Gram minor, in a two-output test. The full positive
    Hankel minor is the corresponding sum of squared minors. -/
theorem twoCutGram (a b c d : R) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2 := by grind only

/-- Even powers do not distinguish a negative maximal energy branch,
    whereas its sign stays visible in all the odd one-way products. -/
theorem evenSign (x : R) (n : Nat) : (-x)^(2*n)=x^(2*n) := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, Semiring.pow_add, Semiring.pow_add, ih]
    grind only

theorem oddSign (x : R) (n : Nat) : (-x)^(2*n+1)= -(x^(2*n+1)) := by
  rw [Semiring.pow_succ, Semiring.pow_succ, evenSign]
  grind only

#print axioms outerSumEven
#print axioms twoCutGram
end LQG.SpinFoam.UnreflectedBandSpectrum
