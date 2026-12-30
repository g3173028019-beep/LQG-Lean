import LQG.Kinematics.WilsonPetalOrientation

/-! Finite positive spin transport between geometric Weyl seas:
actual shortest-arc quaternion, and nonzero curvature of commuting
additive densitized triad displacements. -/
namespace LQG.Kinematics.KS.ShapeSpinTransport
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

def pureQ (v : V R) : Q R := ⟨0,v⟩
def liftNum (n m : V R) : Q R := ⟨1+n.dot m,n.cross m⟩
theorem shortest_intertwines (n m : V R) (hn:n.dot n=1) (hm:m.dot m=1) :
    (liftNum n m).prod (pureQ n)=(pureQ m).prod (liftNum n m) := by
  dsimp [V.dot] at hn hm
  apply Q.ext <;> dsimp [liftNum,pureQ,Q.prod,V.scale,V.plus,V.cross,V.dot] <;> grind
theorem shortest_norm (n m : V R) (hn:n.dot n=1) (hm:m.dot m=1) :
    (liftNum n m).norm=2*(1+n.dot m) := by
  change (1+n.dot m)*(1+n.dot m)+(n.cross m).dot (n.cross m)=_
  rw [V.cross_gram,hn,hm,V.dot_comm m n]
  grind

/-- w=(u p₁,v p₂,p₃), true spin principal symbol up to common scale.
The normalized spherical-area numerator on an (E₁,E₂) rectangle. -/
theorem shape_curvature_num (u v a b c : R) :
    (⟨u*a,v*b,c⟩ : V R).dot ((⟨a,0,0⟩ : V R).cross ⟨0,b,0⟩)=a*b*c := by
  dsimp [V.dot,V.cross]; grind
theorem atan_den (u v : R) :
    1+u^2+v^2+(u*v)^2=(1+u^2)*(1+v^2) := by grind
theorem mixed_partial (u v S : R) (hs:S^2=1+u^2+v^2) :
    S^2-v^2=1+u^2 := by grind
end LQG.Kinematics.KS.ShapeSpinTransport
