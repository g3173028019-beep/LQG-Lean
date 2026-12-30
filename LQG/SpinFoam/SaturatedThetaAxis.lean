import Std
namespace LQG.SpinFoam.SaturatedThetaAxis
theorem jacobianDet (a b c : Nat) :
    (b*(a+c))*(c*(a+b)) = (b*c)*(b*c)+(a*b*c)*(a+b+c) := by
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl
theorem spread (a b c x y : Nat) :
    (a+b+c)*(b*x*x+c*y*y)+(b*c*x*y+b*c*x*y) =
    (b*x+c*y)*(b*x+c*y)+a*b*x*x+a*c*y*y+b*c*x*x+b*c*y*y := by
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl
def sechNum : Nat → Nat | 0 => 2 | m+1 => 2*(m+1)*sechNum m
def sechDen : Nat → Nat | 0 => 1 | m+1 => (2*(m+1)+1)*sechDen m
theorem longitudinalMoments : 15*sechNum 2=16*sechDen 2 ∧ 35*sechNum 3=32*sechDen 3 := by decide
end LQG.SpinFoam.SaturatedThetaAxis
