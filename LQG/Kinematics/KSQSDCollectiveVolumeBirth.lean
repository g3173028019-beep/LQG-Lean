import LQG.Kinematics.KSQSDCollectiveLocalMarginal

/-! Exact original local zero-volume departure within the true
collective positive scalar proper flow, with a dynamical driver. -/
namespace LQG.Kinematics.KS.QSDCollectiveVolumeBirth
open Lean.Grind

section
variable {R:Type} [Ring R]
def c (a b:R):R:=a*b-b*a

/-- The true second Heisenberg derivative retains the middle
volume wing when both original source volume wings vanish. -/
theorem double_comm_zero_source (h v z zs:R)
    (hz:v*z=0) (hs:zs*v=0) :
    zs*c h (c h v)*z=-(zs*h*v*h*z+zs*h*v*h*z):=by
  have h1:zs*h*h*v*z=0:=by
    rw [Semiring.mul_assoc (zs*h*h) v z,hz,Semiring.mul_zero]
  have h2:zs*v*h*h*z=0:=by
    rw [hs,Semiring.zero_mul,Semiring.zero_mul,Semiring.zero_mul]
  unfold c
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,←Semiring.mul_assoc,h1,h2]
  grind

end

/-- In the genuine positive Taylor coefficient budget,
a controlled cubic remainder cannot cancel the quadratic
volume departure on a sufficiently short finite event. -/
theorem positive_departure (a c t:Rat) (ha:0<a) (hc:0≤c)
    (ht:0<t) (h:2*c*t≤a) :
    0<a*t*t-c*t*t*t := by
  have hpos:0<a-c*t:=by grind
  have hh:=Rat.mul_pos (Rat.mul_pos hpos ht) ht
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,Semiring.mul_assoc]

end LQG.Kinematics.KS.QSDCollectiveVolumeBirth

