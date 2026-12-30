import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.QSDArcHaarMetric
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
/-- Reversing one actual quaternionic Haar holonomy cancels its scalar
trace and singles out one genuine vector pairing. -/
theorem arc_vector (u b:Q R):(u.prod b).tr-(u.bar.prod b).tr= -4*u.v.dot b.v := by
 dsimp [Q.prod,Q.bar,Q.tr,V.neg,V.dot];grind
/-- Positive complementary tetrahedral orientation: reassemble one newly
created arc from both triples and both directions before taking its norm. -/
theorem complement (h hb k l:R):h*k-hb*k-h*l+hb*l=(h-hb)*(k-l) := by grind
/-- Gauss-tangent derivative changes one complementary leg and compensates
its partner. The real derivative of volume then uses this very cross product. -/
theorem GaussRoute (a b c u:V R) (t:R):
 V.vol (c.plus (V.scale t u)) a b-V.vol c a b=t*(u.dot (a.cross b)) := by
 change (c.plus (V.scale t u)).dot (a.cross b)-c.dot (a.cross b)=_
 rw [V.dot_add,V.dot_scale];grind
#print axioms arc_vector
#print axioms GaussRoute
end LQG.Geometry.QSDArcHaarMetric
