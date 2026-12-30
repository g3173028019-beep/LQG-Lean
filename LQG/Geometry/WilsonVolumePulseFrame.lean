import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.WilsonVolumePulseFrame
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
/-- Three true fundamental traces spanning the chord cotangent at the
identity: the determinant of their imaginary axes is precisely |a cross b|². -/
theorem chordFrame (x y:Q R):V.vol x.v y.v (x.prod y).v =
 (x.v.cross y.v).dot (x.v.cross y.v) := by
 dsimp [V.vol,V.dot,V.cross,V.plus,V.scale,Q.prod];grind
theorem marker (t:R):
 let s:=3*t^2-2*t^3
 let d:=6*t-6*t^2
 s=(3-2*t)*t^2 ∧ 1-s=(1+2*t)*(1-t)^2 ∧ d=6*t*(1-t) := by
 dsimp
 constructor
 · rw [show (3:Nat)=2+1 by decide,Semiring.pow_succ];grind
 · constructor <;> grind
/-- Detecting a variation in the ordered axes' relative angle: unlike the
linearized complete configuration data, their scalar traces alone miss it. -/
theorem pairA (a b u v t h:R):(a*b-u*v*(t+h))-(a*b-u*v*t)= -(u*v*h) := by grind
#print axioms chordFrame
end LQG.Geometry.WilsonVolumePulseFrame
