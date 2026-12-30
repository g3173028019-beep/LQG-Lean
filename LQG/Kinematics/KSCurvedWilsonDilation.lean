import LQG.Kinematics.WilsonPetalOrientation

/-! Exact Haar/heat data of the true graph compression for curved
Wilson contacts. One additional singlet character channel realizes
the infinite multiplicity in the analytical construction. -/
namespace LQG.Kinematics.KS.CurvedWilsonDilation
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R : Type} [CommRing R]

def act (q h : Q R) := (q.prod h).prod q.bar
def tracAdj (q : Q R) :=
  (act q ⟨0,⟨1,0,0⟩⟩).v.x+
  (act q ⟨0,⟨0,1,0⟩⟩).v.y+
  (act q ⟨0,⟨0,0,1⟩⟩).v.z
/-- Verify 4 w²=1+χ₁ using the actual adjoint quaternion matrix. -/
theorem character_square (q : Q R) (hq:q.norm=1) :
    4*q.s^2=1+tracAdj q := by
  dsimp [Q.norm,V.dot] at hq
  dsimp [tracAdj,act,Q.prod,Q.bar,V.dot,V.cross,V.scale,V.plus,V.neg]
  grind

/-- Four times the conditional variance in terms of t=exp(-τ/4).
This manifest variance has no leading defect at u²=1. -/
theorem heat_noise (t u : R) :
  1+t^8*(4*u^2-1)-4*(t^3*u)^2=
    (1-t^2)*((1-t^2)*(1+2*t^2+3*t^4)+4*t^6*(1-u^2)) := by grind

/-- A multiplicity-one sharp joint spectral model gives rank-one
matrix densities on each two-dimensional input, over C as well. -/
theorem one_fibre_det (x y xc yc : R) :
    (xc*x)*(yc*y)-(xc*y)*(yc*x)=0 := by grind

/-- In the compatible tangent Darboux plane the excess squared
noise product is exactly the Euclidean scalar-product square. -/
theorem tangent_noise (a b c d : R) :
    (a^2+b^2)*(c^2+d^2)-(a*d-b*c)^2=(a*c+b*d)^2 := by grind

end LQG.Kinematics.KS.CurvedWilsonDilation