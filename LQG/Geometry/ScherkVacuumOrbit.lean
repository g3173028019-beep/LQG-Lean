import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.ScherkVacuumOrbit
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]
def row1 (x y:R):V R:=⟨x,y,0⟩
def row2 (x y:R):V R:=⟨y,-x,0⟩
def row3 (l:R):V R:=⟨0,0,l⟩
def ns (x y:R):R:=x*x+y*y
theorem maximalGraph (c p q:R) : (1-q*q)*(c*(1-p*p))+(1-p*p)*(-(c*(1-q*q)))=0 := by grind
theorem rotated (c s x y:R) : ns (c*x-s*y) (s*x+c*y)=(c*c+s*s)*ns x y := by dsimp [ns];grind
theorem vacuum (x y l:R) : 2*ns x y+l*l-((row1 x y).dot (row1 x y)+(row2 x y).dot (row2 x y)+(row3 l).dot (row3 l))=0 := by dsimp [ns,row1,row2,row3,V.dot];grind
theorem allBarbero (g w l x y:R) (p:V R) (h:g*l+w=0) :
 ((V.scale g (V.scale (-w) (row1 x y))).plus (V.scale (g*g) ((row2 x y).cross (row3 l)))).dot p=0 ∧
 ((V.scale g (V.scale (-w) (row2 x y))).plus (V.scale (g*g) ((row3 l).cross (row1 x y)))).dot p=0 ∧
 ((row3 (-(ns x y))).plus (V.scale (g*g) ((row1 x y).cross (row2 x y)))).dot p= -(1+g*g)*ns x y*p.z := by
 dsimp [row1,row2,row3,ns,V.dot,V.scale,V.plus,V.cross]; constructor <;> first | grind | (constructor <;> grind)
theorem tidal (g w l x y:R) (h:g*l+w=0) :
 g*((V.scale l (row1 x y)).dot (V.scale (-w) (row1 x y))+(V.scale l (row2 x y)).dot (V.scale (-w) (row2 x y)))=2*w*w*ns x y := by
 dsimp [row1,row2,ns,V.dot,V.scale];grind
#print axioms allBarbero
#print axioms tidal
end LQG.Geometry.ScherkVacuumOrbit
