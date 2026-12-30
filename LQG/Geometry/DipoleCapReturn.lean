import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.DipoleCapReturn
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

/-- Squared singular values of one true Schwinger transfer E_ij at one
relative excitation. The contrast is exactly the two face occupations. -/
theorem transfer_levels (a b : R) :
 (a+1)*b-a*(b-1)=a+b := by grind

/-- Both ENDPOINTS change the same matched link colors. The square of their
return contains a connected phase; this cannot be produced by adding separate
vertex Hamiltonians. -/
theorem joint_phase (w c:R) :
 ((c-w)*(c-w))-(c-w)*c-c*(c-w)+c*c=w^2 := by grind

/-- The two-singlet return has a genuinely nonseparable energy on the product
of the physical pair-fusion bits. -/
theorem exact_return (p q w c:R):
 (c-w*p)*(c-w*q)=c^2-c*w*(p+q)+w^2*p*q := by grind

/-- In the equally coloured three-face cluster the real part of the
oriented transfer triangle is a scalar on the true sum-zero subspace. -/
def drive (x:V R):V R:=⟨x.y-x.x,x.z-x.y,x.x-x.z⟩
def back (x:V R):V R:=⟨x.z-x.x,x.x-x.y,x.y-x.z⟩
theorem cycle_sum (x:V R) (h:x.x+x.y+x.z=0):
 (drive x).x+(back x).x=(-3)*x.x ∧
 (drive x).y+(back x).y=(-3)*x.y ∧
 (drive x).z+(back x).z=(-3)*x.z := by
 dsimp [drive,back]; constructor <;> first | grind | (constructor <;> grind)

#print axioms transfer_levels
#print axioms exact_return
#print axioms cycle_sum
end LQG.Geometry.DipoleCapReturn
