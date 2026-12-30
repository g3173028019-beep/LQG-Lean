import LQG.Geometry.SpinorialLinkStar
namespace LQG.Geometry.ChiralBoundarySphere
open Lean.Grind LQG.Kinematics.PetalOrientation LQG.Geometry.SpinorialLinkStar
variable {R : Type} [CommRing R]
def one (n t k : V R) : Q R := (imag (n.cross t)).prod (imag k)
def shape (n : V R) (a b c d f g : R) : Q R :=
 qadd (qadd (one n ⟨1,0,0⟩ ⟨a,b,c⟩) (one n ⟨0,1,0⟩ ⟨b,d,f⟩)) (one n ⟨0,0,1⟩ ⟨c,f,g⟩)
theorem normalContraction (n z : V R) (a b c d f g : R) :
 (shape n a b c d f g).s=0 ∧
 (shape n a b c d f g).v.dot z=(⟨a*n.x+b*n.y+c*n.z,b*n.x+d*n.y+f*n.z,c*n.x+f*n.y+g*n.z⟩ : V R).dot z-(a+d+g)*(n.dot z) := by
 constructor <;> dsimp [shape,one,imag,qadd,Q.prod,V.plus,V.scale,V.cross,V.dot] <;> grind
theorem rotateTangents (g u s : R) :
 s*(g*u)-(g*u)*s=0 ∧ (g*u)*(g*u)+s*s=s*s+(g*g)*(u*u) := by constructor <;> grind
theorem misnerSharp (g u s : R) :
 1-(s*s-u*u)=1-(s*s+g*g*(u*u))+(1+g*g)*(u*u) ∧ (u+s)*(u-s)=u*u-s*s := by constructor <;> grind
theorem boostInvariance (u s a b : R) (w : a*a-b*b=1) :
 (a*s+b*u)*(a*s+b*u)-(a*u+b*s)*(a*u+b*s)=s*s-u*u := by grind
theorem threeOnShellCuts : (0:Int)^2+30^2=900 ∧ (-18:Int)^2+24^2=900 ∧ (-24:Int)^2+18^2=900 ∧ (24:Int)^2-24^2=0 ∧ (18:Int)^2-32^2=(-700) := by decide
#print axioms normalContraction
#print axioms boostInvariance
end LQG.Geometry.ChiralBoundarySphere
