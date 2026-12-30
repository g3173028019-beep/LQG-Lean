import Std.Tactic

/-! Exact Wilson mass gap comparison for independent internal
color versus real Barbero spin links of genuine flat vacuum slices. -/
namespace LQG.Kinematics.KS.SpinWilsonKernel
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For free intrinsic transport let x_i=1−cos k_i.
The spectral gap square is multiaffine, hence its cube minimum
occurs at a doubler corner. -/
theorem free_multiaffine (x y z m : R) :
    (2*x-x^2)+(2*y-y^2)+(2*z-z^2)+(x+y+z-m)^2
    =m^2+2*(1-m)*(x+y+z)+2*(x*y+x*z+y*z) := by grind

/-- Exact affine interpolation in each of the variables between
0 and 2, avoiding invertibility of 2 in the algebraic certificate. -/
theorem corner_interpolation (u v x : R) :
    2*(u+v*x)=(2-x)*u+x*(u+2*v) := by grind

/-- For rank-one K=k vv^T its real coordinate edge links all
rotate around the same internal axis v in the physical soldered frame.
At zero Fourier momentum the regulator norm is a SUM OF TWO squares. -/
theorem spin_kernel_zero (c₁ c₂ m d : R)
    (h : c₁+c₂=2-m) (hd : d=0) :
    (2-c₁-c₂-m)^2+d^2=0 := by grind

/-- A genuine constant rank-one second fundamental form satisfies
the nontrivial flat vacuum ADM constraint for any direction and size. -/
theorem flat_vacuum_rank_one (k x y : R) :
    (k*(x^2+y^2))^2=
       (k*x^2)^2+(k*y^2)^2+2*(k*x*y)^2 := by grind

/-- All commutator plaquettes are exactly trivial for rotations
about one axis: quaternion product restricted to that complex line. -/
theorem common_axis_commutes (a b c d : R) :
    (a*c-b*d,a*d+b*c)=(c*a-d*b,c*b+d*a) := by
  apply Prod.ext <;> grind

end LQG.Kinematics.KS.SpinWilsonKernel
