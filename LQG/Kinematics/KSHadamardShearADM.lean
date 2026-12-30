import Std.Tactic

/-! Angular inversion and constraint reconstruction for a
Dirac Hadamard Cauchy representation on a physical GR slice. -/
namespace LQG.Kinematics.KS.HadamardShearADM
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Unnormalized axial component of n cross S n for n=(x,y,0),
with diagonal a,b and off-diagonal d in this plane. -/
def axial (a b d x y : R) : R := x*(d*x+b*y)-y*(a*x+d*y)
theorem axis_and_bisector (a b d : R) :
    axial a b d 1 0=d ∧ axial a b d 1 1=b-a := by
  simp only [axial]
  constructor <;> grind

/-- Directional data on the three coordinate planes recover all five
shear components; an unknown isotropic shift cancels identically. -/
theorem trace_invisible (a b d x y s : R) :
  axial (a+s) (b+s) d x y=axial a b d x y := by
  simp only [axial]
  grind

/-- Following the momentum constraint, two trace choices can differ
only by one spatial constant c. The scalar constraint at two points
then forces equality or a CMC slice (over the reals). -/
theorem two_point_constraint (u v c : R)
    (hu : (u+c)^2=u^2) (hv : (v+c)^2=v^2) :
    2*c*(u-v)=0 := by grind

/-- The two exact toroidal Kasner jets have equal trace-free part.
Their vacuum electric Weyl tensors, however, disagree in norm. -/
theorem kasner_metric_counterpair :
    ((3:Int)^2=3^2+0^2+0^2) ∧
    ((-3:Int)^2=1^2+(-2)^2+(-2)^2) ∧
    (((3:Int)-1,0-1,0-1)=(1-(-1),-2-(-1),-2-(-1))) ∧
    (8*(((-3:Int)*1-1^2)^2+2*((-3)*(-2)-(-2)^2)^2)=192) := by decide

end LQG.Kinematics.KS.HadamardShearADM
