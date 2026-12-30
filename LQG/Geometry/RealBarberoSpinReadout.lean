import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.RealBarberoSpinReadout
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
def im (a b c:R):Q R:=⟨0,⟨a,b,c⟩⟩
def add (a b:Q R):Q R:=⟨a.s+b.s,a.v.plus b.v⟩
theorem contraction (a b c p q r u v w:R):
 add (add ((im 1 0 0).prod (im a p q)) ((im 0 1 0).prod (im u b r))) ((im 0 0 1).prod (im v w c))=⟨-(a+b+c),⟨r-w,v-q,p-u⟩⟩:=by
 apply Q.ext <;> dsimp [add,im,Q.prod,V.plus,V.dot,V.scale,V.cross] <;> grind
theorem spinLap (a b c p q r:R): add (add ((im a p q).prod (im a p q)) ((im p b r).prod (im p b r))) ((im q r c).prod (im q r c))=⟨-(a^2+b^2+c^2+2*(p^2+q^2+r^2)),V.zero⟩:=by
 apply Q.ext <;> dsimp [add,im,Q.prod,V.zero,V.plus,V.dot,V.scale,V.cross] <;> grind
theorem opposite (a b c t:V R): ((b.cross c).cross (c.cross a)).dot t=V.vol a b c*(c.dot t):=by dsimp [V.cross,V.dot,V.vol];grind
theorem shell (c:R): (2*c+2*c-c)^2-((2*c)^2+(2*c)^2+(-c)^2)=0 ∧ (2*c+2*c+c)^2-((2*c)^2+(2*c)^2+c^2)=16*c^2:=by constructor <;> grind
#print axioms contraction
#print axioms opposite
end LQG.Geometry.RealBarberoSpinReadout
