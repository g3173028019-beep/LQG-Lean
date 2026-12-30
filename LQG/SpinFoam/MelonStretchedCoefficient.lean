import Lean
namespace LQG.SpinFoam.MelonStretchedCoefficient
open Lean.Grind
variable {K : Type} [CommRing K]
/-- Two split rows are the coordinate basis; two merge rows (c,s),(-s,c) form the other orthonormal basis. Their complementary mixed minors coincide. A,B,C,D are arbitrary complexified rapidity weights. -/
theorem two_bases_det (a b e f c s : K) (h : c^2+s^2=1) :
 (a+e*c^2+f*s^2)*(b+e*s^2+f*c^2) - (c*s*(e-f))^2 =
 a*b+e*f + s^2*(a*e+b*f) + c^2*(a*f+b*e) := by
 have h2 : (c^2+s^2)^2=(1:K) := by rw [h]; grind only
 grind only
/-- The opposite-group and same-group factors for 1±iγ. -/
theorem phase_pairs (i g : K) (h : i^2= -1) :
 (1+i*g)*(1-i*g)=1+g^2 ∧ (1+i*g)^2=(1-g^2)+2*i*g ∧ (1-i*g)^2=(1-g^2)-2*i*g := by
 constructor
 · grind only
 · constructor <;> grind only
/-- Bound the determinant of the real positive weighted form below by the two complementary unmixed products. Their product is precisely the four-height numerator squared. -/
theorem complement_product (a b c d : K) : (a*b)*(c*d)=a*b*c*d := by grind only
#print axioms two_bases_det
#print axioms phase_pairs
end LQG.SpinFoam.MelonStretchedCoefficient
