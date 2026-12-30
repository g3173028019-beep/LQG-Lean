import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.PlanarVolumeRank
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def m2 (u v:R×R):R:=u.1*v.2-u.2*v.1
def leg (p:R×R) (z:R):V R:=⟨p.1,p.2,z⟩
def q3 (a b c:R×R) (x y z:R):R:=dot (leg a x) (cross (leg b y) (leg c z))
def slope (c p:R×R):R:=c.1*p.1+c.2*p.2
theorem reconstruct (a b p:R×R) (x y z:R):q3 a b p x y z=m2 a b*z-m2 p b*x-m2 a p*y:=by simp only [q3,m2,leg,dot,cross];grind
theorem tilt (a b p t:R×R) (x y z:R):q3 a b p (x+slope t a) (y+slope t b) (z+slope t p)=q3 a b p x y z:=by simp only [q3,leg,slope,dot,cross];grind
theorem anchors (a b p q r:R×R) (u v x y z:R):m2 a b*q3 p q r x y z=m2 p q*q3 a b r u v z+m2 q r*q3 a b p u v x+m2 r p*q3 a b q u v y:=by simp only [q3,m2,leg,dot,cross];grind
theorem magnetic_zero (a b c:R×R):q3 a b c 0 0 0=0:=by simp only [q3,leg,dot,cross];grind
#print axioms reconstruct
#print axioms anchors
#print axioms magnetic_zero
end LQG.Geometry.PlanarVolumeRank
