import LQG.Geometry.SpinorialLinkStar
namespace LQG.Geometry.BarberoGaugeRigidity
open Lean.Grind LQG.Kinematics.PetalOrientation LQG.Geometry.SpinorialLinkStar
variable {R : Type} [CommRing R]
def deriv (a : R) (b d l : V R) : V R := (V.scale a d).plus (b.cross l)
def curl (x y z : V R) : V R := ⟨y.z-z.y,z.x-x.z,x.y-y.x⟩
theorem quatJet (a : R) (b k l p : V R) :
 (((⟨a,b⟩ : Q R).prod (imag k)).s-((imag l).prod ⟨a,b⟩).s = -(b.dot (sub k l))) ∧
 (sub (((⟨a,b⟩ : Q R).prod (imag k)).v) (((imag l).prod ⟨a,b⟩).v)).dot p =
 ((V.scale a (sub k l)).plus (b.cross (k.plus l))).dot p := by
 constructor <;> dsimp [sub,imag,V.neg,Q.prod,V.scale,V.plus,V.cross,V.dot] <;> grind
theorem divCurl (a : R) (b p : V R) (d₁ d₂ d₃ d₁₂ d₁₃ d₂₃ l₁ l₂ l₃ l₁₂ l₁₃ l₂₃ : R) :
 let x := deriv a b ⟨d₁,d₁₂,d₁₃⟩ ⟨l₁,l₁₂,l₁₃⟩
 let y := deriv a b ⟨d₁₂,d₂,d₂₃⟩ ⟨l₁₂,l₂,l₂₃⟩
 let z := deriv a b ⟨d₁₃,d₂₃,d₃⟩ ⟨l₁₃,l₂₃,l₃⟩
 x.x+y.y+z.z=a*(d₁+d₂+d₃) ∧ (curl x y z).dot p=(l₁+l₂+l₃)*(b.dot p)-(⟨l₁*b.x+l₁₂*b.y+l₁₃*b.z,l₁₂*b.x+l₂*b.y+l₂₃*b.z,l₁₃*b.x+l₂₃*b.y+l₃*b.z⟩ : V R).dot p := by
 dsimp [deriv,curl,V.scale,V.plus,V.cross,V.dot]; constructor <;> grind
theorem fourMass (t u v w : R) :
 4*(144*t+144*u+144*v+144*w)-24*(288*t+144*u+72*v+36*w)+36*(432*t+144*u+48*v+16*w)-16*(576*t+144*u+36*v+9*w)=144*w := by grind
#print axioms quatJet
#print axioms divCurl
end LQG.Geometry.BarberoGaugeRigidity
