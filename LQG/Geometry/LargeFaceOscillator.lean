import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.LargeFaceOscillator
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

/-- Horizontal rescaling of true face vectors multiplies triple products by
the square of the transverse scale. Minkowski geometric volume has half
this determinant weight in area-vector coordinates. -/
def widen (r:R) (a:V R):V R:=⟨r*a.x,r*a.y,a.z⟩
theorem widen_triple (r:R) (a b c:V R):
 V.vol (widen r a) (widen r b) (widen r c)=r^2*V.vol a b c := by
 dsimp [widen,V.vol,V.dot,V.cross]; grind

/-- Real and imaginary parts in two *independent* oscillator modes give the
remaining oriented affine triangle, the signed Bloch-y component. -/
theorem relative_triangle (e f n:V R) (x y z t:R):
 V.vol ((V.scale x e).plus (V.scale y f)) ((V.scale z e).plus (V.scale t f)) n
 = (x*t-y*z)*V.vol e f n := by
 dsimp [V.vol,V.scale,V.plus,V.cross,V.dot]; grind

/-- The common scalar affine freedom of stereographic spinor coordinates
leaves every ordered pair of relative affine differences projectively fixed. -/
theorem relative_orbit (a b p q x y:R):
 ((a*p+b)-(a*q+b))*(x-y)=((a*x+b)-(a*y+b))*(p-q) := by grind

/-- The two distinct positive eigenvalues for two excitations, obtained by
integrating the even parts of the actual spin-one coherent densities.
end = 3/4*(2/3+2/7), middle = 3/2*(2/3-2/7). -/
theorem two_excitation : (3/4 : Rat)*(2/3+2/7)=5/7 ∧
  (3/2 : Rat)*(2/3-2/7)=4/7 := by decide +kernel
/-- True Casimir area B differs from j+1/2 by the inverse of a large
positive sum: use u=B-j and rationalize without floating point. -/
theorem exact_area_shift (j u:R) (h:(j+u)^2=j*(j+1)):
 (1-2*u)*(4*j+1+2*u)=1 := by grind

#print axioms exact_area_shift
#print axioms relative_triangle
#print axioms two_excitation
end LQG.Geometry.LargeFaceOscillator
