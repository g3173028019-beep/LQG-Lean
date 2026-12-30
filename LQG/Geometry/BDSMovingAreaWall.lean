import LQG.Kinematics.WilsonPetalOrientation

namespace LQG.Geometry.BDSMovingAreaWall
open Lean.Grind

variable {R : Type} [CommRing R]
/-- Loss in each resultant when measured along a boosted axis with direction cosine c. -/
def loss (a p c : R) : R := a - p*c

theorem losses (a b p c : R) :
    loss a p c = (a-p)+p*(1-c) ∧
    loss a p c - loss b p c = a-b := by
  dsimp [loss]; constructor <;> grind

/-- For two opening faces the squared coherent spinor wedge is (1-c)/2.
The right side is positive at a small positive missed signed area h. -/
theorem two_face_open (a b c h : R)
    (hcos : (a+b-h)^2 = a^2 + b^2 + 2*a*b*c) :
    2*a*b*(1-c) = h*(2*(a+b)-h) := by grind

/-- Equal and opposite transverse components, with the exact total resultant. -/
theorem open_height (a b t x y : R) (hx : x+y=t)
    (hs : a^2-x^2=b^2-y^2) :
    2*t*x=t^2+a^2-b^2 ∧ 2*t*y=t^2+b^2-a^2 := by
  constructor <;> grind

/-- If l small-cluster faces retain only l-1 relative complex fluctuations, the
largest possible axial-boost prefactor is two radial orders short of nonintegrability. -/
theorem tip_power (k l d : Int) (hk : 2 ≤ k) (hl : 2 ≤ l) (hd : 1 ≤ d) :
    2*(max 0 (l-k-d)) < 2*(l-1) := by
  omega

#print axioms two_face_open
#print axioms tip_power
end LQG.Geometry.BDSMovingAreaWall
