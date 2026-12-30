import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.PrismDarkSectorWindow
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
/-- Twice the cap flux is a cross-product. The identity fixes the three lateral determinant factors. -/
theorem affine_prism (a b t : V R) :
  (a.cross b).dot ((b.cross t).cross (t.cross a))=((a.cross b).dot t)^2 := by
  dsimp [V.cross,V.dot]; grind
/-- A closed lateral flux triangle contributes three identical oriented triples. -/
theorem lateral (w x y : V R) :
  let z:=V.scale (-1) (x.plus y)
  w.dot (x.cross y)+w.dot (y.cross z)+w.dot (z.cross x)=3*w.dot (x.cross y) := by
  dsimp [V.scale,V.plus,V.cross,V.dot]; grind
def divPow (x y:R) : Nat → R
  | 0 => 0
  | k+1 => x^k+y*divPow x y k
theorem divided_pow (x y:R) (k:Nat) : x^k-y^k=(x-y)*divPow x y k := by
  induction k with
  | zero => simp only [Semiring.pow_zero,divPow]; grind
  | succ k ih =>
    simp only [Semiring.pow_succ,divPow]
    grind
/-- Write the complements of Cayley-Hamilton defect filters as energy times a polynomial, with no inverse. -/
theorem energy_polynomial (r s d x:R) (m:Nat) :
  let p:=x^3-r*x^2+s*x-d
  (-d)^m-p^m=x*(-(x^2-r*x+s))*divPow (-d) p m := by
  dsimp
  rw [divided_pow]
  grind
#print axioms affine_prism
#print axioms energy_polynomial
end LQG.Geometry.PrismDarkSectorWindow
