import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.BDSResonantWall
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
def ray (a b h:R):V R:=⟨h*a,h*b,h⟩
/-- On the exactly collinear wall the first nonzero magnetic triple is the affine area of three small transverse slopes. -/
theorem slope (a b c e x y z t u:R):
  ((ray a b z).cross (ray c e t)).dot (ray x y u)
  =z*t*u*((c-a)*(y-b)-(e-b)*(x-a)) := by
  dsimp [ray,V.dot,V.cross]; grind
structure Moments (S:Type) where
  mass:S
  mean:S
  second:S
def productSum (a b:Moments R):Moments R:=
  ⟨a.mass*b.mass,a.mean*b.mass+a.mass*b.mean,
   a.second*b.mass+2*a.mean*b.mean+a.mass*b.second⟩
def var (a:Moments R):R:=a.mass*a.second-a.mean^2
theorem variance_product (a b:Moments R):
  var (productSum a b)=b.mass^2*var a+a.mass^2*var b := by
  dsimp [var,productSum]; grind
theorem bernoulli (p:R):var ⟨1,p,p⟩=p*(1-p) := by dsimp [var];grind
#print axioms slope
#print axioms variance_product
end LQG.Geometry.BDSResonantWall
