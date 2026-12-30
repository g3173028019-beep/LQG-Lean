import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.MatchedDualCurrent
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
theorem tetra (a b c p q:V R): (b.cross c).dot p*(a.dot q)+(c.cross a).dot p*(b.dot q)+(a.cross b).dot p*(c.dot q)=V.vol a b c*(p.dot q):=by dsimp [V.dot,V.cross,V.vol];grind
theorem common_face (a x y f:R): a*(f-x)+(-a)*(f-y)=a*(y-x):=by grind
#print axioms tetra
end LQG.Geometry.MatchedDualCurrent
