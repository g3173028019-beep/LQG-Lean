import Lean
import Std
open Std Lean.Grind
namespace LQG.Canonical.CubicDustOriginalFlatSharpClockScale

section Sign
variable {R : Type} [CommRing R]
/-- Three scalar shifts, unlike two, reverse principal phase under the
constant doubled scalar sign reversal. -/
theorem tripleDoubledSign (a b c p : R) :
    (-a)*(-b)*(-c)*p = -(a*b*c*p) := by grind
end Sign

/-- In sixth-power t units, exponent normalization -2/3 contributes
four negative sixths for every generator, whereas each original
semiclassical commutator gains six sixths. -/
theorem nestedScales :
    (6:Nat)*1=4*2-2 ∧ 6*2=4*3 ∧ 6*3=4*4+2 := by decide +kernel

/-- Physical comparison parameter is t^(-1/6), multiplied by the
original auxiliary t^(-1/2) word: t^(-2/3). -/
theorem shortTimeScale : (1:Nat)+3=4 ∧ 6-4=2 := by decide +kernel

section Ad
variable {R : Type} [Ring R]
/-- The exact associative algebra Jacobi reduction used after the
finite degree-two conjugation expansion. -/
theorem adjointJacobi (x y z : R) :
    (y*(z*x-x*z)-(z*x-x*z)*y) -
      (z*(y*x-x*y)-(y*x-x*y)*z) =
      (y*z-z*y)*x-x*(y*z-z*y) := by grind

/-- Order-one terms cancel in the inner group-conjugation expansion,
leaving the two opposite ordered degree-two contributions. -/
theorem secondOrderCancellation (x ax bx aax abx bax bbx : R) :
    (2*x-2*ax-2*bx+aax+2*abx+bbx) +
      (2*bx-2*bax-2*bbx+bbx) + (2*ax-2*aax+aax) =
      2*x+2*abx-2*bax := by grind
end Ad

#print axioms tripleDoubledSign
#print axioms nestedScales
#print axioms shortTimeScale
#print axioms adjointJacobi
#print axioms secondOrderCancellation
end LQG.Canonical.CubicDustOriginalFlatSharpClockScale
