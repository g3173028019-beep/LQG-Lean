import Std.Tactic
/-! Principal symbol of the true three-dimensional Witten spinor
and gauge-invariant asymptotic norm test on the quaternion geon.
Real spinor coefficients are quaternionic; no scalar surrogate
for the Dirac equation is substituted. -/
namespace LQG.Kinematics.KS.GeonWitten
open Lean.Grind
structure Q (R : Type) where
  w : R
  x : R
  y : R
  z : R
variable {R : Type} [CommRing R]
def add (a b : Q R) : Q R := ⟨a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (c : R) (a : Q R) : Q R := ⟨c*a.w,c*a.x,c*a.y,c*a.z⟩
def li (a : Q R) : Q R := ⟨-a.x,a.w,-a.z,a.y⟩
def lj (a : Q R) : Q R := ⟨-a.y,a.z,a.w,-a.x⟩
def lk (a : Q R) : Q R := ⟨-a.z,-a.y,a.x,a.w⟩
def vx (x y z : R) (a : Q R) := add (scale x (li a)) (add (scale y (lj a)) (scale z (lk a)))
def term (s c : R) (e v : Q R) := add (scale s e) (scale (-3*c) v)
theorem pole_monogenic (x y z : R) (a : Q R) :
  let d:=x^2+y^2+z^2
  let v:=vx x y z a
  add (li (term d x (li a) v)) (add (lj (term d y (lj a) v)) (lk (term d z (lk a) v))) =
      ⟨0,0,0,0⟩ := by
  dsimp [term,li,lj,lk,vx,scale,add]; congr 1 <;> grind

/-- Upper-sign axis is x. Cyclic relabellings cover the other
two nontrivial characters of the quaternion deck group. -/
theorem axial_norm_difference (k x y z : R) (unit:x^2+y^2+z^2=1) :
  4*k*((1-1-1)-3*(x^2-y^2-z^2))=8*k*(1-3*x^2) := by grind
theorem trivial_norm_coefficient (k x y z : R) (unit:x^2+y^2+z^2=1) :
  4*k*(3-3*(x^2+y^2+z^2))=0 := by grind
/-- Quadratic spinor norm: a pure imaginary order s² pole field
cannot alter the real norm at that order. -/
theorem norm_jet (h a x y z : R) :
  (1+a*h^3)^2+(x*h^2)^2+(y*h^2)^2+(z*h^2)^2 =
  1+2*a*h^3+h^4*(x^2+y^2+z^2+a^2*h^2) := by grind
theorem fixed_frame_signatures :
   ((1:Int)-3*1^2,(1:Int)-3*0^2,(1:Int)-3*0^2)=(-2,1,1) := by decide
end LQG.Kinematics.KS.GeonWitten
