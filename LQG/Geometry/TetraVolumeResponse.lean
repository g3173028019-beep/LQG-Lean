import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.TetraVolumeResponse
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
/-- These are two genuine column changes, not derivatives of a chosen
orientation branch. Their squared determinants are normalized fourth volumes. -/
theorem pulse (a b c u:V R) (t:R) :
 (V.vol (a.plus (V.scale t u)) b c)^2-
 (V.vol (a.plus (V.scale (-t) u)) b c)^2=
 4*t*(V.vol a b c)*(V.vol u b c) := by
 change ((a.plus (V.scale t u)).dot (b.cross c))^2-
   ((a.plus (V.scale (-t) u)).dot (b.cross c))^2=_
 rw [V.dot_add,V.dot_add,V.dot_scale,V.dot_scale]
 change _=4*t*(a.dot (b.cross c))*(u.dot (b.cross c))
 grind
/-- Response to an unknown column evaluated on the original matrix columns:
the cofactor frame times the original fluxes is the observed scalar matrix. -/
theorem response_rows (a b c:V R):
 let q:=V.vol a b c
 q*(a.dot (b.cross c))=q^2 ∧ q*(b.dot (b.cross c))=0 ∧ q*(c.dot (b.cross c))=0 := by
 dsimp [V.vol]
 constructor
 · rw [show (2:Nat)=1+1 by decide,Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
 · constructor <;> dsimp [V.dot,V.cross] <;> grind
#print axioms pulse
#print axioms response_rows
end LQG.Geometry.TetraVolumeResponse
