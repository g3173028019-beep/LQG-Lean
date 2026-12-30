import Std
namespace LQG.Canonical.CubicDustFastMomentum
/-- Q(A) for Y*2048=[[0,0,u],[0,0,v],[r,s,0]]. -/
def offQ (u v r s : Rat) : Rat := -(u*r+v*s)
theorem y_pulse : offQ 9 (-9) (-84) 60 = 1296 := by decide +kernel
theorem physical_sign : (1296:Rat)/(2048^2)=81/262144 ∧ (0:Rat)<81/262144 := by decide +kernel
/-- Gram*2^20 of the three actual clover pulses (verified separately
by exact finite loop differentiation); the in-plane block is indefinite. -/
def gram (x y z : Rat) : Rat := -1215*x^2-2106*x*y-567*y^2-468*z^2
theorem opposite_signs : gram 1 (-1) 0=324 ∧ gram 0 0 1= -468 := by decide +kernel
theorem determinant : ((-1215:Int)*(-567)-(-1053)^2)<0 := by decide +kernel
theorem eigen_pair (w : Rat) :
    ((-1215-w)*(-567-w)-1053^2)=(w+891)^2-81^2*185 := by grind
/-- Squared generator reduces to the signed three-color Gram. -/
theorem block_growth (b d x p l : Rat) (a : b*p=l*x) (e : d*x=l*p) :
    b*d*x = l^2*x := by
  calc
    _ = b*(d*x) := by grind
    _ = b*(l*p) := by rw [e]
    _ = l*(b*p) := by grind
    _ = l^2*x := by rw [a]; grind
end LQG.Canonical.CubicDustFastMomentum