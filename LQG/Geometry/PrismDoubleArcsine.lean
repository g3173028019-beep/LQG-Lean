import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.PrismDoubleArcsine
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
/-- Exact reduction of three lateral cross products under five-face Gauss closure. -/
theorem bending (s x y : V R) :
  let t:=x.plus y
  let z:=V.scale (-1) (s.plus t)
  let d:=x.plus (V.scale (-1) y)
  V.scale 2 (((x.cross y).plus (y.cross z)).plus (z.cross x))
  = d.cross ((V.scale 2 s).plus (V.scale 3 t)) := by
  dsimp [V.scale,V.plus,V.cross]
  congr 1 <;> grind
/-- Signed volume's two independent phase amplitudes after passing to the sum and difference torus. -/
theorem phases (a b ca sa cb sb:R) :
  2*(a*ca*sb-b*sa*cb)=(a-b)*(sa*cb+ca*sb)-(a+b)*(sa*cb-ca*sb) := by grind
theorem turning (p s c a b:R) (h:2*p*s*c=1-p^2-s^2)
    (u:2*a=2*p+3*s*c) (v:2*b=3*s+2*p*c) :
    4*p*a=p^2+3-3*s^2 ∧ 2*s*b=1+2*s^2-p^2 := by constructor <;> grind
theorem caustic (a b:R) : (a+b)^2-(a-b)^2=4*a*b := by grind
#print axioms bending
#print axioms turning
end LQG.Geometry.PrismDoubleArcsine
