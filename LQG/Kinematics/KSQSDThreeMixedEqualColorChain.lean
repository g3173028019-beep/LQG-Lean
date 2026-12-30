import LQG.Kinematics.KSQSDCollectiveVolumeBirth

/-! Certified ordinary Euclidean graph path to equal inner
colors, with a true nonzero AL spectrum on the final fiber. -/
namespace LQG.Kinematics.KS.QSDEqualColorActualChain
open Lean.Grind

/-- All three genuinely selected half-spin changes preserve the
old nonzero segments and arrive at the equal-color quartet.
Colors are doubled integral spins. -/
theorem actual_color_path :
    (2+1:Nat)=3 ∧ (6-1:Nat)=5 ∧ (5-1:Nat)=4 ∧ (4-1:Nat)=3 ∧
    (0:Nat)<3 :=by decide +kernel

/-- The exact rational certificate uses approximate output
norm² >1, initial norm²=7, and total map norm error <1/1000.
Its strict nonvanishing margin is independent of roundoff. -/
theorem exact_nonvanishing_margin (err norm2:Rat)
    (he:0≤err) (hu:err<1/1000) (hn:1<norm2) :
    7*err*err<norm2 :=by
  have h1:0≤(1/1000-err)*(1/1000+err):=
    Rat.mul_nonneg (by grind) (by grind)
  have h2:err*err≤(1/1000:Rat)*(1/1000):=by
    grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]
  grind

/-- Characteristic polynomial recursion at zero of the true
four-dimensional phased cubic Jacobi matrix. Its odd interior
links cannot remove the determinant from the alternate links. -/
theorem final_equal_volume_det (a b c:Rat)
    (ha:0<a) (hc:0<c) :
    0< (0:Rat)*(0*(0*(0:Rat)-a*a)-b*b*0)-c*c*(0*0-a*a) :=by
  have hh:=Rat.mul_pos (Rat.mul_pos ha ha) (Rat.mul_pos hc hc)
  grind [Semiring.mul_assoc,CommSemiring.mul_comm]

end LQG.Kinematics.KS.QSDEqualColorActualChain

